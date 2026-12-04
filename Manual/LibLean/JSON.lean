/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Wojciech Nawrocki
-/

import VersoManual
import Manual.Meta
import Manual.ZhDocString.Upstream

import Lean.Data.Json

open Verso.Genre Manual InlineLean
open Lean

#doc (Manual) "JSON" =>
%%%
tag := "JSON"
%%%

{name}`Json` 数据类型表示 [JSON](https://www.json.org/json-en.html) 值。
要使用该类型及相关功能，请导入 {module}`Lean.Data.Json`。

{zhdocstringFrom Json +allowMissing}

JSON 可以表示任意精度的有理数。
Lean 使用 {name}`JsonNumber` 保存这些数，分别记录尾数和负指数。
请注意，用 JavaScript 解码时，这些数可能会[损失精度](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/JSON#lossless_number_serialization)。

{zhdocstringFrom JsonNumber +allowMissing}

用 {name}`Json.parse` 将 JSON 文本解析为 {name}`Json` 值。
{name}`Json.parse` 对刻意构造的输入未必稳健。
例如，指数很大的数 `1e100000` 在输入中只占八个字节，解析后的值却需要约 41 千字节内存。

{zhdocstringFrom Json.parse}

反过来，{name}`Json` 值有两种渲染为文本的方式。
若要得到紧凑表示，调用 {name}`Json.compress`。
若要生成人类易读的输出，调用 {name}`Json.render` 或 {name}`Json.pretty`。

{zhdocstringFrom Json.compress +allowMissing}

{zhdocstringFrom Json.render +allowMissing}

{zhdocstringFrom Json.pretty +allowMissing}

# 字面量语法
%%%
file := "Literal-Syntax"
tag := "lib-json-Literal-Syntax"
%%%

除了直接使用 {name}`Json` 的构造子，还可以在 `json%` 关键字后用标准记法写出 JSON 值。

:::syntax term (title := "JSON 项")
```grammar
json% $_:json
```
:::

`json%` 字面量中的对象键可以省略引号，类似于 [JavaScript 的对象字面量](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Guide/Working_with_objects#using_object_initializers)。
用 `$()` 定界符可以插入具有 {name}`FromJson` 实例的值，包括 {name}`Json` 值。

:::example "使用 JSON 字面量"
```imports -show
import Lean.Data.Json
```
```lean -show
open Lean
```
JSON 字面量支持值插值，通过 `$` 切换到 Lean 语法。
如果键是合法的 Lean 标识符，就不需要双引号：
```lean (name := jsonInterp)
variable (j : Json)

#check json% {
  "a": 1,
  "b": [2, 3],
  c: null,
  d: $(j)
}
```
```leanOutput jsonInterp
Json.mkObj [("a", Json.num 1), ("b", Json.arr #[Json.num 2, Json.num 3]), ("c", Json.null), ("d", toJson j)] : Json
```
:::

JSON 字面量的完整文法如下。

:::comment
因 https://github.com/leanprover/reference-manual/issues/966. 而使用 `freeSyntax`。
:::
:::freeSyntax json (title := "JSON 字面量") -open
```grammar
`( json|null)
*****
`( json|true)
*****
`( json|false)
*****
`( json|$_:str)
*****
`( json|$[-]? $_:num)
*****
`( json|$[-]? $_:scientific)
*****
`( json|[ $[$_:json],* ])
*****
`( json|{ $[$_:jsonIdent : $_:json],* })
*****
"$("$_:term")"
```
:::

:::freeSyntax Lean.Json.jsonIdent (title := "JSON 字段名") -open
```grammar
`(Lean.Json.jsonIdent| $_:ident)
*****
`(Lean.Json.jsonIdent| $_:str)
```
:::

# 序列化
%%%
file := "Serialization"
tag := "lib-json-Serialization"
%%%

{name}`ToJson` 和 {name}`FromJson` 类型类分别支持将 Lean 值序列化为 JSON 和从 JSON 反序列化。
导入 {module}`Lean.Data.Json.FromToJson` 即可使用这项功能。

对许多 Lean 类型，可以自动派生其 JSON 表示。
默认编码见下文 {name}`ToJson` 的文档。

:::example "将结构体序列化为 JSON"
```imports -show
import Lean.Data.Json.FromToJson
```
```lean -show
open Lean
```
这个结构体会被序列化为 JSON 对象，每个字段对应一个键：
```lean (name := fooJson)
structure Foo where
  x : Bool := true
  y : String := "abc"
  z? : Option Nat := some 1
deriving ToJson, FromJson

#eval toJson { : Foo }
```
```leanOutput fooJson +show
{"z": 1, "y": "abc", "x": true}
```

因为 {name}`Foo.z?` 是名称以问号结尾的 {name}`Option` 字段，当它的值为 {name}`none` 时就会被省略：
```lean (name := fooJson2)
#eval toJson { z? := none : Foo }
```
```leanOutput fooJson2
{"y": "abc", "x": true}
```
:::

{zhdocstringFrom ToJson +allowMissing}

{zhdocstringFrom FromJson +allowMissing}

编写自定义 JSON 编码器和解码器时，可以使用许多辅助函数。

创建 JSON 值的辅助函数包括 {name}`Json.mkObj`、{name}`Json.setObjVal!` 和 {name}`Json.setObjValAs!` 等。

解码 JSON 时则可以使用 {name}`Json.isNull`、{name}`Json.getStr?`、{name}`Json.getNat?`、{name}`Json.getInt?`、{name}`Json.getBool?`、{name}`Json.getArr?`、{name}`Json.getArrVal?`、{name}`Json.getObjVal?`、{name}`Json.getObjValD` 和 {name}`Json.getObjValAs?`。
