/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual

/-! # The `chat` directive

A conversation, drawn like a messaging app: our messages are bubbles on the right, the agent's on
the left, with a link to the full transcript underneath.

```
:::chat (transcript := "https://…")
> user: Hello, can you help? A long message continues on lines
  indented to line up with the text after `>`.

> agent: Sure, here you go!
:::
```

A message `> thinking:` stands for the agent's work between two messages. It is drawn as a faint
centred line, `… thinking …` (or the text after `thinking:`), linked to the transcript when there
is one; a conversation with such a line has no separate transcript line underneath.

Each message is a block quotation whose text starts with `user:`, `agent:` or `thinking:`; the rest of the
quotation (any Verso blocks: several paragraphs, lists, code) is the message. A line that starts
with another `>` starts another quotation, and so another message. The optional
argument `transcript` is the address of the full transcript (without it, the last line says
that the transcript is to come).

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
  | thinking
deriving Repr, BEq, ToJson, FromJson

instance : Quote Side where
  quote
    | .user => mkCIdent ``Side.user
    | .agent => mkCIdent ``Side.agent
    | .thinking => mkCIdent ``Side.thinking

/-- The arguments of `chat`. -/
structure Config where
  transcript : Option String

instance : FromArgs Config DocElabM where
  fromArgs :=
    Config.mk <$> .named `transcript .string true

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
.chat .chat-message.chat-thinking {
  align-self: center;
  max-width: 100%;
  font-size: 0.9rem;
  font-style: italic;
  color: #55555c;
  color: var(--chat-label);
}
.chat .chat-thinking > :first-child { margin: 0; }
.chat .chat-thinking a { color: inherit; text-decoration: underline; }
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

-- One message: which side it is on, and (for `thinking`) the transcript.
block_extension Block.message (side : Side) (transcript : Option String) where
  data := Json.arr #[toJson side, toJson transcript]
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some fun _ go _ data content => do
      let .arr #[sideJson, trJson] := data
        | Verso.reportError s!"chat: malformed message data {data.compress}"; pure .empty
      let .ok (side : Side) := fromJson? sideJson
        | Verso.reportError s!"chat: malformed side {sideJson.compress}"; pure .empty
      let .ok (transcript : Option String) := fromJson? trJson
        | Verso.reportError s!"chat: malformed transcript {trJson.compress}"; pure .empty
      let inner : Html ← if content.isEmpty then pure html%{… thinking …}
        else content.mapM go
      let linked : Html := match transcript with
        | some url => html%{<a href={url}>{inner}</a>}
        | none => inner
      if side == .thinking then
        return html%{<div class="chat-message chat-thinking">{linked}</div>}
      let cls := match side with
        | .user => "chat-message chat-user"
        | .agent => "chat-message chat-agent"
        | .thinking => "chat-message chat-thinking"
      pure html%{
        <div class={cls}>
          <div class="chat-bubble">{← content.mapM go}</div>
        </div>
      }

-- The conversation, with the transcript line underneath (unless a `thinking` line links to it).
block_extension Block.chat (transcript : Option String) (caption : Bool) where
  data := Json.arr #[toJson transcript, toJson caption]
  traverse _ _ _ := pure none
  toTeX := none
  extraCss := [css]
  toHtml :=
    open Verso.Output.Html in
    some fun _ go _ data content => do
      let .arr #[trJson, capJson] := data
        | Verso.reportError s!"chat: malformed data {data.compress}"; pure .empty
      let .ok (transcript : Option String) := fromJson? trJson
        | Verso.reportError s!"chat: malformed data {data.compress}"; pure .empty
      let .ok (caption : Bool) := fromJson? capJson
        | Verso.reportError s!"chat: malformed data {data.compress}"; pure .empty
      let link : Html := match transcript with
        | some url => html%{<a href={url}>Full transcript</a>}
        | none => html%{Full transcript: to come}
      let cap : Html := if caption then html%{<figcaption class="chat-transcript">{link}</figcaption>}
        else .empty
      pure html%{
        <figure class="chat">
          {← content.mapM go}
          {cap}
        </figure>
      }

/-- Splits `user: …` or `agent: …` off the start of a message's first paragraph. -/
def splitSpeaker (s : String) : Option (Side × String) :=
  let s := s.trimAsciiStart.copy
  if s.startsWith "user:" then some (.user, (s.drop 5).trimAsciiStart.copy)
  else if s.startsWith "agent:" then some (.agent, (s.drop 6).trimAsciiStart.copy)
  else if s.startsWith "thinking:" then some (.thinking, (s.drop 9).trimAsciiStart.copy)
  else none

private def badMessage : MessageData :=
  m!"Each message of `chat` is a block quotation that starts with `user:`, `agent:` or \
    `thinking:`, as in \
    `> user: Hello`. A long message continues on indented lines, not on lines that start with \
    another `>`."

/-- Elaborates one message, `> user: …`, `> agent: …` or `> thinking: …`. -/
def elabMessage (cfg : Config) (b : VersoBlock) : DocElabM (Side × Term) := do
  let .blockquote q := b.view | throwErrorAt b badMessage
  let some first := q.content[0]? | throwErrorAt b badMessage
  let .para p := VersoBlock.view first | throwErrorAt first badMessage
  let some firstInline := p.content[0]? | throwErrorAt first badMessage
  let .text t := VersoInline.view firstInline | throwErrorAt first badMessage
  let some (side, rest) := splitSpeaker t.getVersoText | throwErrorAt first badMessage
  let restInlines ← (p.content.extract 1).mapM elabInline
  let inlines ← if rest.isEmpty then pure restInlines
    else do pure (#[← ``(Verso.Doc.Inline.text $(quote rest))] ++ restInlines)
  let more ← (q.content.extract 1).mapM elabBlock
  let blocks ← if inlines.isEmpty && more.isEmpty then pure #[]
    else do pure (#[← ``(Verso.Doc.Block.para #[$inlines,*])] ++ more)
  let tr := if side == .thinking then cfg.transcript else none
  return (side, ← ``(Verso.Doc.Block.other
    (Block.message $(quote side) $(quote tr)) #[$blocks,*]))

/-- A conversation between us and an agent; see the module documentation. -/
@[directive]
def chat : DirectiveExpanderOf Config
  | cfg, blocks => do
    let msgs ← blocks.mapM (elabMessage cfg)
    let caption := !(msgs.any (·.1 == .thinking) && cfg.transcript.isSome)
    let msgs := msgs.map (·.2)
    ``(Verso.Doc.Block.other (Block.chat $(quote cfg.transcript) $(quote caption)) #[$msgs,*])

end Manual.Chat
