/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Intro
import Manual.QuickStart
import Manual.Examples
import Manual.Agent
import Manual.Specs
import Manual.Large
import Manual.Trust
import Manual.Roadmap
import Manual.OddsAndEnds

open Verso.Genre Manual

#doc (Manual) "`asm_extern`: verified assembly behind Lean's `@[extern]`" =>
%%%
authors := ["Kim Morrison"]
shortTitle := "asm_extern"
%%%

This manual explains how to replace Lean functions with x86-64 assembly code at runtime
without having to trust the assembly: you provide a proof that the assembly code does the same thing, in Kraken's semantic model,
as the logical Lean model.

Even better, because Lean only accepts the `@[asm_extern]` attribute once the proof is in place,
you can use it as a constraint on an AI agent helping you write either the proof, or even the assembly code itself.
You set up the Lean logical model (or even leave that flexible, and just specify constraints in Lean), and then ask the agent
to write an efficient assembly code replacement.
Lean and `@[asm_extern]` ensure correctness of the assembly code, and benchmarking can ensure the performance of the agentically generated assembly.


{include 1 Manual.Intro}

{include 1 Manual.QuickStart}

{include 1 Manual.Examples}

{include 1 Manual.Agent}

{include 1 Manual.Specs}

{include 1 Manual.Large}

{include 1 Manual.Trust}

{include 1 Manual.Roadmap}

{include 1 Manual.OddsAndEnds}
