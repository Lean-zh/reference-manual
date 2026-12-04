/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Wojciech Nawrocki
-/

import VersoManual
import Manual.Meta
import Manual.ZhDocString.Upstream

import Lean.Data.Html

open Verso.Genre Manual InlineLean
open Lean Parser Html
open Verso.Code.External (lit)

#doc (Manual) "HTML" =>
%%%
tag := "HTML"
%%%

{name}`Html` 类型表示 HTML 内容。
导入 {module}`Lean.Data.Html.Basic` 即可使用该类型。

{zhdocstringFrom Html}

这个归纳类型包含序列构造子，因此它的值可以表示有多个根的 HTML _森林_。
因而可以像 {lean}`Html.seq #[.text "Paragraph.", .element "br" #[] .empty]` 这样将内容组织在一起，但同一内容也有了多种表示。
例如，{lean}`Html.seq #[]`、{lean}`Html.seq #[Html.seq #[]]` 以及其他无穷多个表达式都表示空 HTML 森林。
为此，{name}`Html.isEmpty` 能识别所有渲染为空字符串的输入，包括结构复杂的表示。
一般而言，使用 {name}`Html` 的函数应能处理输入的所有可能形式。

{zhdocstringFrom Html.isEmpty}

另一方面，产生 {name}`Html` 的函数可以尽可能简化其表示，以提高效率。
例如，{name}`Html.append` 会合并 {name}`Html.seq` 节点。

{zhdocstringFrom Html.append}

{name}`Html.ofCollection`、{name}`Html.ofArray` 和 {name}`Html.ofList` 等智能构造子也会做这种简化，应优先于直接调用 {name}`Html.seq`。

{zhdocstringFrom Html.ofCollection}

{zhdocstringFrom Html.ofArray}

{zhdocstringFrom Html.ofList}

# 渲染
%%%
file := "Rendering"
tag := "lib-html-Rendering"
%%%

{module}`Lean.Data.Html.Printer` 模块中定义的 {name}`render` 函数将 HTML 值转换成浏览器可以解析的字符串。

{zhdocstringFrom render}

# 字面量语法
%%%
file := "Literal-Syntax"
tag := "lib-html-Literal-Syntax"
%%%

导入 {module}`Lean.Data.Html` 即可使用 HTML 字面量记法。
将字面量写在 `html%{}` 定界符内，Lean 会将其{ref "elaborators"}[详译]为 {name}`Html` 值。

:::syntax term (title := "HTML 项")
```grammar
html%{$html:content}
```
:::

:::example "HTML 字面量"
```imports -show
import Lean.Data.Html
```
```lean -show
open Lean
```

下面的 HTML 字面量产生一个类型为 {name}`Html` 的值：
```lean (name := htmlLit)
#eval html%{Hello, <b>world</b>!}
```
{lit}`b` 元素前后的文字分别由 {name}`Html.text` 节点表示：
```leanOutput htmlLit
seq #[text "Hello, ", element "b" #[] (text "world"), text "!"]
```
:::

HTML 内容是由零个或多个内容项组成的序列。

:::comment
下方的 `attr*` 会被解析为属性名，因此悬停提示有误。
:::
:::freeSyntax contentItem (title := "HTML 内容项") -open
```grammar
$_:text
*****
`(Lean.Html.Syntax.comment|<!-- comment -->)
*****
`(Lean.Html.Syntax.element|<tagName attr*>$_:content</tagName>)
*****
`(Lean.Html.Syntax.element|<tagName attr*/>)
*****
"{"$_:term"}"
*****
"{..."$_:term"}"
```
:::

:::freeSyntax Lean.Html.Syntax.attr (title := "HTML 属性") -open
```grammar
`(Lean.Html.Syntax.attr|attrName=$_:str)
*****
`(Lean.Html.Syntax.attr|attrName={$_:term})
*****
`(Lean.Html.Syntax.attr|attrName )
*****
`(Lean.Html.Syntax.attr|{$_:term})
*****
`(Lean.Html.Syntax.attr|{... $_:term})
```
:::

::::leanSection
```lean -show
variable {html : Html} {htmls : Array Html}
  {ρ : Type} [ForIn Id ρ Html] {htmls' : ρ}
  {attr : String × String} {attrs : Array (String × String)}
  {σ : Type} [ForIn Id σ (String × String)] {attrs' : σ}
  {val : String}
```

:::paragraph
除了标准 HTML 的特性，以上文法还包含用花括号表示的{deftech (key := "html-interpolation")}[插值]。
插值是在语法中留出的位置，用类型合适的 Lean 项填充，类似于{ref "string-interpolation"}[字符串插值]。
以下位置可以使用插值：

: 内容

  - 用 {lean}`html%{<tag>{html}</tag>}` 插入单个值 {typed}`html : Html`。
    从 {name}`String` 到 {name}`Html` 的强制转换会创建 {name Html.text}`text` 节点，因此也可以用这种语法插入字符串。
  - 要插入多个值，可用 {lean}`html%{<tag>{...htmls}{...htmls'}</tag>}`；这些值可以来自数组 {typed}`htmls : Array Html`，也可以来自具有 {lean}`ForIn Id ρ Html` 实例的任意集合 {typed}`htmls' : ρ`。

: 属性

  - 用 {lean}`html%{<tag {attr} />}` 插入单个属性 {typed}`attr : String × String`。
  - 用 {lean}`html%{<tag {...attrs} {...attrs'} />}` 插入多个属性。它们可以来自数组 {typed}`attrs : Array (String × String)`，也可以来自具有 {lean}`ForIn Id σ (String × String)` 实例的任意集合 {typed}`attrs' : σ`。

: 属性值

  用 {lean}`html%{<tag attr-name={val} />}` 插入属性值 {typed}`val : String`。
:::
::::

文本和双引号括起的属性值中的 [HTML 字符引用](https://html.spec.whatwg.org/dev/syntax.html#character-references)会被解码为相应的 Unicode 字符。

:::example "HTML 字面量中的字符引用"
```imports -show
import Lean.Data.Html
```
HTML 字面量支持字符引用：
```lean (name := htmlLit)
#eval html%{&lt;}
```
```leanOutput htmlLit
text "<"
```
也支持十进制和十六进制的数字字符引用：
```lean (name := htmlULit)
#eval html%{&#8594; Both! &#x2190;}
```
```leanOutput htmlULit
text "→ Both! ←"
```
未知的命名字符引用会被拒绝：
```lean (name := htmlBadLit) +error
#eval html%{&nonExistentChar;}
```
```leanOutput htmlBadLit
Invalid HTML named character reference `&nonExistentChar;`
```
:::

HTML 内容中的空白遵循以下规则：
- 如果一段空白含有换行符（U+000A 或 U+000D），且其两侧不都是文本，就删除这段空白。
- 其余连续空白均合并成一个空格（U+0020）。

:::example "HTML 字面量中的空白"
```imports -show
import Lean.Data.Html
```
下列 HTML 语法在文本内部和标签之间都含有空白：
```lean (name := htmlWS)
#eval html%{
  <ul>
    <li>Item  1</li>
    <li>Item
    2</li>
    <li>Item <b>3</b></li>
  </ul>
}
```
生成的数据中，大部分空白已被删除。
保留的空白被规范化为单个空格：
```leanOutput htmlWS
element "ul" #[]
  (seq
    #[element "li" #[] (text "Item 1"), element "li" #[] (text "Item 2"),
      element "li" #[] (seq #[text "Item ", element "b" #[] (text "3")])])
```
第一个列表项被规范化为 {lean}`"Item 1"`，只含一个空格。
因为第一个列表项的这段空白不含换行符，所以空白被合并。
第二个列表项被规范化为 {lean}`"Item 2"`。换行和缩进两侧都是文本，因此它们合并成一个空格。
第三个列表项保留了 {lean}`"Item "` 末尾的空格，因为它不含换行符，合并为单个空格后也没有变化。
其余空白全部删除。
:::

解析器没有为 {lit}`pre`、{lit}`script` 或 {lit}`style` 等 HTML 元素提供特殊处理。
{lit}`pre` 内部的空白遵循相同的规范化规则。
如需保留特定的空白形式，可以将含有所需空白的字符串插入其中。

同样，{lit}`script` 或 {lit}`style` 元素中的 {lit}`<` 字符会被解析为元素开始标记。
花括号 {lit}`{` 和 {lit}`}` 属于插值语法，因此不能直接写入文本节点。
直接插入字符串会创建 {name}`Html.text` 值。由于 {name}`Html.text` 在渲染时会被转义，这种方法无法正确嵌入任意 JavaScript 或 CSS 内容。
例如，HTML 输出会将 {lit}`<` 渲染为 {lit}`&lt;`，所得 JavaScript 无效。
可以插入 {name}`Html.raw` 值来嵌入 JavaScript 和 CSS 内容。

:::example "HTML 字面量中的预格式化文本"
```imports -show
import Lean.Data.Html
```
下面这个 {lit}`pre` 元素中的空白会被规范化：
```lean (name := htmlPre)
#eval html%{<pre>
def f (x : Nat) :=
  x + 1
</pre>}
```
```leanOutput htmlPre
element "pre" #[] (text "def f (x : Nat) := x + 1")
```
插入字符串则可以保留原来的空白：
```lean (name := htmlPreStr)
#eval html%{<pre>{"def f (x : Nat) :=\n  x + 1"}</pre>}
```
```leanOutput htmlPreStr
element "pre" #[] (text "def f (x : Nat) :=\n  x + 1")
```
:::

:::example "HTML 字面量中的脚本"
```imports -show
import Lean.Data.Html
```
```lean -show
open Lean
```
这段脚本中的 {lit}`<` 被解析为标签的起始字符：
```lean (name := htmlScriptErr) +error
#eval html%{<script>if (a < b) f();</script>}
```
```leanOutput htmlScriptErr
unexpected character ' '; expected tag name
```
字符引用会先被解码，但渲染时所得文本又会转义：
```lean (name := htmlScriptRef)
#eval html%{<script>if (a &lt; b) f();</script>}.render
```
浏览器不解码脚本中的字符引用，因此这段 JavaScript 无效：
```leanOutput htmlScriptRef
"<script>if (a &lt; b) f();</script>"
```
插入 {name}`Html.raw` 可原样保留脚本：
```lean (name := htmlScriptRaw)
#eval html%{<script>{Html.raw "if (a < b) { f(); }"}</script>}.render
```
```leanOutput htmlScriptRaw
"<script>if (a < b) { f(); }</script>"
```
:::

## 自定义详译器
%%%
file := "Custom-elaborators"
tag := "lib-html-Custom-elaborators"
%%%

除了 {name}`Html` 类型，HTML 语法也支持详译为自定义类型。
它在 {module}`Lean.Data.Html.Syntax` 中实现，由一组 {name}`Parser` 组成。
顶层解析器是 {name}`Syntax.content`。
这里没有声明{ref "syntax-categories"}[语法类别]。

_视图_函数将解析得到的语法组织成便于处理的形式，供详译器使用。
例如，{name}`Syntax.Content.view` 将 {name}`Syntax.Content` 节点描述为一系列内容项。
（{name}`Syntax.Content` 是 {lean}`TSyntax Syntax.contentKind` 的别名。）

:::sectionNote
{module}`Lean.Data.Html.Elab` 中的 `html%{}` 字面量详译器展示了如何使用视图。
:::

{zhdocstringFrom Syntax.Content.view}

{zhdocstringFrom Syntax.ContentItemView +allowMissing}

视图处理空白和字符引用解码的细节，简化了详译器的实现。

视图每次只展开一层。它描述当前的语法节点，而其构造子的参数仍是普通的 {name}`Lean.TSyntax`，并没有递归展开成视图。
例如，{name}`Syntax.ContentItemView.element` 的参数类型是 {name}`Syntax.Element`（{lean}`TSyntax Syntax.elementKind` 的别名），并非 {name}`Syntax.ElementView`。
基于视图的详译器在需要检查下一层语法时，再调用相应的视图函数。

## 与 WHATWG 规范的一致性
%%%
file := "Adherence-to-WhatWG-Specification"
tag := "lib-html-Adherence-to-WhatWG-Specification"
%%%

这套 HTML 语法针对在 Lean 中编写 HTML 内容进行了优化，解析已有 HTML 文档并非其设计目标。
因此，它不保证完全符合 [WHATWG 规范](https://html.spec.whatwg.org/multipage/syntax.html)。
不过，其实现力求在大多数情况下与规范一致，已知差异记录在相应解析器的文档中。
