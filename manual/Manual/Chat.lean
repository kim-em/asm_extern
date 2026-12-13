/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual

/-! # The `chat` directive

A conversation, drawn like a messaging app: our messages are bubbles on the right, the agent's on
the left, each under a small name label, with a link to the full transcript underneath.

```
:::chat (transcript := "https://…")
> user: Hello, can you help? A long message continues on lines
  indented to line up with the text after `>`.

> agent: Sure, here you go!
:::
```

Each message is a block quotation whose text starts with `user:` or `agent:`; the rest of the
quotation (any Verso blocks: several paragraphs, lists, code) is the message. A line that starts
with another `>` starts another quotation, and so another message. The optional
arguments are `transcript`, the address of the full transcript (without it, the last line says
that the transcript is to come), and `userName` and `agentName`, the labels (`Us` and `Agent` by
default).

The colours follow the page's `color-scheme` (light unless the page opts into dark), and every
bubble sets both its background and its text colour, so each pair meets WCAG AA contrast on its
own. In forced-colours mode the bubbles keep their outlines. -/

open Lean
open Verso Doc Elab ArgParse Output Html
open Verso.Genre.Manual

namespace Manual.Chat

/-- The two sides of the conversation. -/
inductive Side where
  | user
  | agent
deriving Repr, BEq, ToJson, FromJson

instance : Quote Side where
  quote
    | .user => mkCIdent ``Side.user
    | .agent => mkCIdent ``Side.agent

/-- The arguments of `chat`. -/
structure Config where
  transcript : Option String
  userName : String
  agentName : String

instance : FromArgs Config DocElabM where
  fromArgs :=
    Config.mk <$> .named `transcript .string true
      <*> ((·.getD "Us") <$> .named `userName .string true)
      <*> ((·.getD "Agent") <$> .named `agentName .string true)

/-- The style sheet, added once to every page. -/
def css : String := r#"
.chat {
  --chat-user-bg: light-dark(#0b57d0, #3d7be0);
  --chat-user-fg: light-dark(#ffffff, #ffffff);
  --chat-agent-bg: light-dark(#e9e9ee, #3a3a40);
  --chat-agent-fg: light-dark(#1b1b1f, #f2f2f5);
  --chat-label: light-dark(#55555c, #c2c2c8);
  margin: var(--verso--box-vertical-margin, 1.5rem) 0;
  padding: 0;
  display: flex;
  flex-direction: column;
  gap: 0.75rem;
}
.chat .chat-message {
  display: flex;
  flex-direction: column;
  max-width: min(36rem, 85%);
}
.chat .chat-message.chat-user {
  align-self: flex-end;
  align-items: flex-end;
}
.chat .chat-message.chat-agent {
  align-self: flex-start;
  align-items: flex-start;
}
.chat .chat-name {
  font-size: 0.8rem;
  color: #55555c;
  color: var(--chat-label);
  margin: 0 0.75rem 0.2rem;
}
.chat .chat-bubble {
  padding: 0.6rem 0.9rem;
  border-radius: 1.1rem;
  border: 1px solid transparent;
  overflow-wrap: anywhere;
}
.chat .chat-user .chat-bubble {
  background-color: #0b57d0;
  color: #ffffff;
  background-color: var(--chat-user-bg);
  color: var(--chat-user-fg);
  border-bottom-right-radius: 0.3rem;
}
.chat .chat-agent .chat-bubble {
  background-color: #e9e9ee;
  color: #1b1b1f;
  background-color: var(--chat-agent-bg);
  color: var(--chat-agent-fg);
  border-bottom-left-radius: 0.3rem;
}
.chat .chat-bubble > :first-child { margin-top: 0; }
.chat .chat-bubble > :last-child { margin-bottom: 0; }
.chat .chat-bubble a, .chat .chat-bubble code { color: inherit; }
.chat .chat-bubble a { text-decoration: underline; }
.chat .chat-transcript {
  align-self: center;
  font-size: 0.9rem;
  color: #55555c;
  color: var(--chat-label);
}
.chat .chat-transcript a { color: inherit; text-decoration: underline; }
@media (forced-colors: active) {
  .chat .chat-bubble { border-color: CanvasText; }
}
"#

-- One message: which side it is on, and the label shown above it.
block_extension Block.message (side : Side) (name : String) where
  data := Json.arr #[toJson side, .str name]
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some fun _ go _ data content => do
      let .arr #[sideJson, .str name] := data
        | Verso.reportError s!"chat: malformed message data {data.compress}"; pure .empty
      let .ok (side : Side) := fromJson? sideJson
        | Verso.reportError s!"chat: malformed side {sideJson.compress}"; pure .empty
      let cls := match side with
        | .user => "chat-message chat-user"
        | .agent => "chat-message chat-agent"
      pure html%{
        <div class={cls}>
          <div class="chat-name">{name}</div>
          <div class="chat-bubble">{← content.mapM go}</div>
        </div>
      }

-- The conversation, with the transcript line underneath.
block_extension Block.chat (transcript : Option String) where
  data := toJson transcript
  traverse _ _ _ := pure none
  toTeX := none
  extraCss := [css]
  toHtml :=
    open Verso.Output.Html in
    some fun _ go _ data content => do
      let .ok (transcript : Option String) := fromJson? data
        | Verso.reportError s!"chat: malformed data {data.compress}"; pure .empty
      let link : Html := match transcript with
        | some url => html%{<a href={url}>Full transcript</a>}
        | none => html%{Full transcript: to come}
      pure html%{
        <figure class="chat">
          {← content.mapM go}
          <figcaption class="chat-transcript">{link}</figcaption>
        </figure>
      }

/-- Splits `user: …` or `agent: …` off the start of a message's first paragraph. -/
def splitSpeaker (s : String) : Option (Side × String) :=
  let s := s.trimAsciiStart.copy
  if s.startsWith "user:" then some (.user, (s.drop 5).trimAsciiStart.copy)
  else if s.startsWith "agent:" then some (.agent, (s.drop 6).trimAsciiStart.copy)
  else none

private def badMessage : MessageData :=
  m!"Each message of `chat` is a block quotation that starts with `user:` or `agent:`, as in \
    `> user: Hello`. A long message continues on indented lines, not on lines that start with \
    another `>`."

/-- Elaborates one message, `> user: …` or `> agent: …`. -/
def elabMessage (cfg : Config) (b : VersoBlock) : DocElabM Term := do
  let .blockquote q := b.view | throwErrorAt b badMessage
  let some first := q.content[0]? | throwErrorAt b badMessage
  let .para p := VersoBlock.view first | throwErrorAt first badMessage
  let some firstInline := p.content[0]? | throwErrorAt first badMessage
  let .text t := VersoInline.view firstInline | throwErrorAt first badMessage
  let some (side, rest) := splitSpeaker t.getVersoText | throwErrorAt first badMessage
  let name := match side with | .user => cfg.userName | .agent => cfg.agentName
  let restInlines ← (p.content.extract 1).mapM elabInline
  let inlines ← if rest.isEmpty then pure restInlines
    else do pure (#[← ``(Verso.Doc.Inline.text $(quote rest))] ++ restInlines)
  let para ← ``(Verso.Doc.Block.para #[$inlines,*])
  let more ← (q.content.extract 1).mapM elabBlock
  ``(Verso.Doc.Block.other (Block.message $(quote side) $(quote name)) #[$para, $more,*])

/-- A conversation between us and an agent; see the module documentation. -/
@[directive]
def chat : DirectiveExpanderOf Config
  | cfg, blocks => do
    let msgs ← blocks.mapM (elabMessage cfg)
    ``(Verso.Doc.Block.other (Block.chat $(quote cfg.transcript)) #[$msgs,*])

end Manual.Chat
