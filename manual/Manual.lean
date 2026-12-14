/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Intro
import Manual.QuickStart
import Manual.Specs
import Manual.Trust
import Manual.Examples
import Manual.Agent
import Manual.Roadmap

open Verso.Genre Manual

#doc (Manual) "`asm_external`: verified assembly behind Lean's `@[extern]`" =>
%%%
authors := ["Kim Morrison"]
shortTitle := "asm_external"
%%%

This manual explains how to write x86-64 assembly, prove with Kraken that it implements a Lean
function, and have compiled Lean code call it, with the proof checked before any of it is linked.

{include 1 Manual.Intro}

{include 1 Manual.QuickStart}

{include 1 Manual.Specs}

{include 1 Manual.Trust}

{include 1 Manual.Examples}

{include 1 Manual.Agent}

{include 1 Manual.Roadmap}
