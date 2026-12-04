/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Wojciech Nawrocki
-/

import VersoManual
import Manual.Meta

import Manual.LibLean.JSON
import Manual.LibLean.HTML

open Verso.Genre Manual InlineLean
open Lean

#doc (Manual) "用作库的 Lean" =>
%%%
tag := "lean-as-a-library"
file := "Lean-as-a-Library"
%%%

Lean 是一种_自举_语言：它的大部分实现，包括解析器、详译器、编译器及元编程框架，都是用 Lean 本身编写的。
导入 `Lean` 库中的模块即可使用这些组件。

`Lean` 库的部分功能也适合一般的程序设计。
这个库演进很快，完善程度与稳定性保证未必能与标准库 `Std` 相比。
此外，该库规模较大，在{tech (key := "metaprogramming phase")}[元编程阶段]以外导入它，可能显著增大编译所得的可执行文件。

{include 1 Manual.LibLean.JSON}

{include 1 Manual.LibLean.HTML}
