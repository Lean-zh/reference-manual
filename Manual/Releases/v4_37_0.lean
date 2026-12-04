/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Joscha Mennicken
-/

import VersoManual
import Manual.Meta
import Manual.Meta.Markdown

open Manual
open Verso.Genre
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Lean 4.37.0-rc2 (2026-12-02)" =>
%%%
tag := "release-v4.37.0"
file := "v4.37.0"
%%%

:::warn
这些发布说明描述的是_候选版本_。
内容可能不完整，后续仍可能调整。
:::

此版本合入了 374 项更改。
除下文列出的 71 项新增功能
和 160 项修复外，
还有 7 项重构、
1 项文档改进、
109 项性能改进、
4 项测试套件改进，
以及 22 项其他更改。

# 语言
%%%
file := "Language"
tag := "Manual-Releases-v4_37_0-Language"
%%%

````markdown

- [#16533](https://github.com/leanprover/lean4/pull/16533)
  `registerReservedNamePredicate` 改为接收两个函数：一个测试名称的最后一个分量，另一个是谓词本身。只有最后一个分量通过测试，名称才可能被保留。

- [#16531](https://github.com/leanprover/lean4/pull/16531)
  修复两个模块实现同一个 `match` 同余方程时出现的“environment already contains”导入错误。

- [#16512](https://github.com/leanprover/lean4/pull/16512)
  修复归纳声明有时未检查松散绑定变量的问题。该问题看起来无害，目前没有发现能由此证明假命题。

- [#16519](https://github.com/leanprover/lean4/pull/16519)
  加快为含大量分支及兜底分支的 `match` 生成 `match` 方程。128 个分支的 `big_match_string` 基准测试约快 14%（#16313）。

- [#16505](https://github.com/leanprover/lean4/pull/16505)
  按需独立生成 `match` 的各个同余方程 `f.match_1.congr_eq_i`，修复 #16502 引入的性能回退。在有许多分支、只有少数方程不能由 `rfl` 证明的 `match`（如字面量或构造子后接兜底分支）中，`big_match_nat_split` 和 `big_match_partial` 分别快了 18% 和 7%。按名称引用 `f.match_1.congr_eq_i` 也只会生成该定理。

- [#16503](https://github.com/leanprover/lean4/pull/16503)
  内核现在只对嵌套实现产生的每个常量做一次类型检查。例如函数的方程定理会请求其 `match` 的方程，以前内核检查这些定理两次；若它们再请求其他定理，则检查三次。为含 128 个字面量分支的 `String → Nat` 函数生成方程约快 25%。这类常量的内核错误也只报告一次，而不再每嵌套一层就重报一次。

- [#16501](https://github.com/leanprover/lean4/pull/16501)
  新增 `shiftLeft.threshold`（默认 65536）。字面量左移超过该阈值时，`whnf`、`simp` 和 `grind` 会给出警告，不再求值，与指数超过 `exponentiation.threshold` 时的行为一致。此前移位量达到 2^32 时会以 `INTERNAL PANIC: Nat.shiftl exponent is too big` 中止进程，例如 `example : (1 <<< 4294967296 : Nat) = 0 := by simp`。`cbv` 和编译器使用相同的固定上限。

- [#16404](https://github.com/leanprover/lean4/pull/16404)
  `do` 详译器会拒绝在 `finally` 块中重新赋值给进入 `try` 时已在作用域内的 `mut` 变量，并在错误消息中列出变量名：

  ```
  A `finally` block cannot reassign the `mut` variable `s`.
  ```

- [#16482](https://github.com/leanprover/lean4/pull/16482)
  将 `csimpCore` 测试改为检查器。它检查由 `csimp` 替换的声明是否标为 `noncomputable`。

- [#16480](https://github.com/leanprover/lean4/pull/16480)
  加快对非递归定义的方程定理的类型检查，适用于定义体按字面量进行 `match` 的情况。对于含 128 个 `String` 字面量分支的 `String → Nat` 函数，生成 `simp [f]` 和 `cbv` 所需的方程定理由 25.7 秒缩短至 15.5 秒。

- [#15856](https://github.com/leanprover/lean4/pull/15856)
  `Lean.Parser.parseHeader` 新增可选的起始位置，使 Verso 等工具能够在较大源文件内解析模块头，同时保留原始源位置。

- [#16477](https://github.com/leanprover/lean4/pull/16477)
  当判别式带有 `h :` 标注且模式是值时，加快 `match` 方程的生成。例如 `match h : s with` 带有 64 个 `String` 字面量分支时，耗时从 1.50 秒降至 0.40 秒。

- [#16476](https://github.com/leanprover/lean4/pull/16476)
  进一步降低内核检查两个 `String` 字面量不相等的证明的开销（改进 #16474）。对共享 512 字符前缀的两个字面量，检查时间从 4.4 毫秒降至 3.5 毫秒。

- [#16474](https://github.com/leanprover/lean4/pull/16474)
  加快构造和检查两个 `String` 字面量不相等的证明。`simp`、`cbv` 以及带 `String` 模式的 `match` 表达式的方程都会使用这类证明。对共享 64 字符前缀的两个字面量，内核检查时间从 1.85 毫秒降至 0.60 毫秒。

- [#16465](https://github.com/leanprover/lean4/pull/16465)
  加快为含大量值模式的 `match` 生成方程。对于有两个判别式、64 个形如 `| "name", 0 => ..` 的分支以及兜底分支的 `match`，耗时从 1.16 秒降至 0.38 秒。

- [#16460](https://github.com/leanprover/lean4/pull/16460)
  当模式含有嵌在构造子中的字面量（如 `| some "a" => ..`）时，加快为多分支 `match` 生成方程。含 32 个此类分支时，生成 `match` 方程从 1.45 秒降至 0.53 秒。

- [#16354](https://github.com/leanprover/lean4/pull/16354)
  加快为对 `String` 字面量作 `match` 的定义生成方程引理。此前有 64 个字面量模式就可能耗尽心跳预算。

- [#16408](https://github.com/leanprover/lean4/pull/16408)
  加快通过良基递归定义的大型 `mutual` 块的详译。清理终止性证明目标的耗时不再与函数数量成正比，避免了整块详译的二次复杂度。此外，含嵌套递归调用（如 `f (f x)`）的函数的函数归纳原理不再为内层调用重复产生归纳假设；按位置命名这些假设的证明需要删去一个名称。

- [#16422](https://github.com/leanprover/lean4/pull/16422)
  简化良基递归 `mutual` 块打包函数的结果类型。若对打包参数作情形拆分的两个分支具有相同的非依赖结果类型，就省略拆分。若各函数结果类型相同，打包函数也具有该类型，与 `ArgsPacker.Mutual.uncurryType` 的文档一致。此前结果类型会对整块的所有函数作拆分，反复出现在定义及展开引理中各次拆分的动机里，使大块的类型检查变慢。

- [#16409](https://github.com/leanprover/lean4/pull/16409)
  将良基递归 `mutual` 块的参数打包成 `PSum` 类型的平衡树，取代向右嵌套的链。打包参数及拆解它们的情形拆分的嵌套深度降为函数数量的对数，大幅减少大块的详译和类型检查开销。函数不超过三个时沿用原有打包方式。

- [#16320](https://github.com/leanprover/lean4/pull/16320)
  修复 #15291 引入的段错误：在同一进程中第二次调用 `withImportModules`，且导入的模块还导入另一个包的根时，可能发生崩溃。

- [#16279](https://github.com/leanprover/lean4/pull/16279)
  修复 `Expr.hasLooseBVar`、`Expr.liftLooseBVars`、`Expr.lowerLooseBVars`、任务优先级，以及内核对归纳声明参数个数的处理。此前大于或等于 `2^32` 的值被静默截断为 32 位，例如内核接受 `numParams := 2^32` 却记录为 `numParams = 0`，而优先级为 `2^32 - 1` 的任务会在调用线程同步运行，未使用专用线程。

- [#15889](https://github.com/leanprover/lean4/pull/15889)
  提高类型类解析结果的缓存复用率。只要搜索用到的各个类的局部实例相同，不同局部上下文就能共享结果；声明或删除某实例只使查过该类的结果失效。构建整个 Mathlib 的实际耗时减少约 2.7%，类型类解析时间减少约 6.7%。

- [#16273](https://github.com/leanprover/lean4/pull/16273)
  在编译器和宏展开中，`set_option maxRecDepth 0` 表示“不限”；内核也将极大的 `maxRecDepth` 视为不限，避免溢出回绕为较小的限制。此前 `maxRecDepth 0` 比 `maxRecDepth 10000` 等设置更严格，`2^60` 等值甚至可能导致很浅的声明被拒绝。

- [#16235](https://github.com/leanprover/lean4/pull/16235)
  生成方程引理 `f.eq_<i>` 时，若须在右侧的 `have` 或 `let` 内拆分 `match`，会保留这些绑定，不再将其值内联到每个方程。内联会复制值，嵌套 `have` 时甚至呈指数增长，也会破坏 `do` 记法引入、`vcgen +jp [f]` 所需的汇合点共享（#16122）。除此之外方程不变，内联 `have` 即可得到原方程。

- [#16252](https://github.com/leanprover/lean4/pull/16252)
  修复生成含强制转换证明的方程引理时出现的内核错误 `unknown constant 'f.match_1.eq_1'`，例如在依赖实参内归约字面量上的 `match` 时。对于定义体消去空类型的定义，现在生成一个陈述展开结果的方程引理，此前不会生成任何引理。

- [#16219](https://github.com/leanprover/lean4/pull/16219)
  修复比较不同 `Float` 或 `Float32` 字面量时的超时，例如为浮点字面量上的 `match` 生成方程引理时。此前合一会同步展开两侧的浮点数模型。

- [#16215](https://github.com/leanprover/lean4/pull/16215)
  修复 `match` 处理 `Float` 和 `Float32` 字面量模式的方式。过去它将表示同一值的字面量（如 `5` 和 `5.0`，或作为 `Float32` 的 `16777216` 和 `16777217`）视作不同模式，可能跳过匹配分支。现在也会报告这类重叠分支冗余。

- [#16208](https://github.com/leanprover/lean4/pull/16208)
  方程引理 `f.eq_<i>` 保留右侧最外层的 `have` 和 `let`，除非拆分 `match` 必须进行 ζ 归约。对于不含 `match` 的定义，`f.eq_1` 现在与 `f.eq_def` 相同。

- [#16138](https://github.com/leanprover/lean4/pull/16138)
  `Kernel.Environment.replay` 在添加互归纳块前先添加其全部成员类型用到的常量。此前只添加引导重放进入该块的成员及各构造子的依赖，因而可能随哈希顺序而以 `unknown constant` 拒绝有效导出。

- [#16132](https://github.com/leanprover/lean4/pull/16132)
  加快实例众多的类型类的解析。

- [#16105](https://github.com/leanprover/lean4/pull/16105)
  将用于长列表的宏改写为项详译器；它遵循原宏的逻辑，但运行明显更快。

- [#16091](https://github.com/leanprover/lean4/pull/16091)
  已知数值字面量类型时，不再为该类型引入元变量。

- [#16078](https://github.com/leanprover/lean4/pull/16078)
  加快长列表字面量的详译。

- [#16047](https://github.com/leanprover/lean4/pull/16047)
  修复结构递归函数的方程引理用 `rfl` 证明时内核检查成本过高的问题。此前为以下定义生成 `f.eq_2` 会导致内核递归过深，`cbv`、`rw [f.eq_2]` 和 `simp [f]` 也随之失败：
  ```lean
  def f : Nat → Nat → Nat
    | 0, x => x
    | n+1, x => f n ((x * 1103515245) % 5)
  ```

- [#16046](https://github.com/leanprover/lean4/pull/16046)
  修复 `theorem t : s = String.ofList l := rfl` 等大型字符串字面量等式的详译耗时呈二次增长的问题。

- [#15959](https://github.com/leanprover/lean4/pull/15959)
  更改 `return` 解析器，允许 `return` 后的项从后续行开始。

- [#15968](https://github.com/leanprover/lean4/pull/15968)
  加快 `Environment.hasUnsafe`。`mkAuxTheorem` 会对每个辅助定理的类型和值调用它，例如 `grind` 产生的每个证明。现在每次遍历只计算一次已导入常量映射，并从中读取。此前 `findAsync?` 会将每个常量包装成 `AsyncConstantInfo`，为此分配包装器、两个 `Task` 和一个 `ConstantVal`。

- [#15955](https://github.com/leanprover/lean4/pull/15955)
  新增 `@[vcgen_simp]` 属性，以便为 `vcgen` 策略收集 `Sym.simp` 定理。

- [#15951](https://github.com/leanprover/lean4/pull/15951)
  若某个局部实例不是自由变量，类型类缓存的规范化就会失败。

- [#15855](https://github.com/leanprover/lean4/pull/15855)
  新增 `mkInstanceNameOfType` 以确定实例的全限定名，并让 delta 派生使用它。

- [#15898](https://github.com/leanprover/lean4/pull/15898)
  将 `@[deprecated]` 用于 `syntax`、`macro`、`elab`、`notation` 或混合定界记法命令时，会像 `deprecated_syntax` 一样弃用所声明的语法。

- [#15942](https://github.com/leanprover/lean4/pull/15942)
  加快查询已导入声明的属性和环境扩展数据，例如可约性状态、标签属性、参数化属性和 `MapDeclarationExtension.find?`。详译期间这类查询非常频繁，结果保持不变。

- [#15921](https://github.com/leanprover/lean4/pull/15921)
  加快 `Expr.consumeTypeAnnotations`，详译器会针对每个应用实参的预期类型调用它。

- [#15920](https://github.com/leanprover/lean4/pull/15920)
  加快 `Expr.cleanupAnnotations`，`match_expr` 和 `let_expr` 会在判别式及其逐层剥离的每个实参上调用它。

- [#15897](https://github.com/leanprover/lean4/pull/15897)
  对已弃用的宏，其宏规则本身不再接受弃用声明检查。

- [#15806](https://github.com/leanprover/lean4/pull/15806)
  使用 `deprecated_syntax` 命令时，可以指定生成替代表达式的语法变换，然后通过代码操作采用该建议。

- [#15879](https://github.com/leanprover/lean4/pull/15879)
  记法、宏及其他经过检查的引用（``` ``(…) ```）现在会在定义处及每个使用处报告已弃用的常量。

- [#15858](https://github.com/leanprover/lean4/pull/15858)
  统一用 `LocalInstance.erase` 和新增的 `LocalInstance.eraseAll` 从局部实例中删除自由变量，不再假定 `fvar` 一定是自由变量。非自由变量的局部实例可用于新的派生框架（#15320）等场景，但不应在可能撤回或清除自由变量的代码中使用。

- [#15863](https://github.com/leanprover/lean4/pull/15863)
  对含大量被推迟的类型类问题的项（如数值的长算术表达式），详译耗时由二次降为线性。例如 `def bla : Nat := 2 ^ 3 * 8 + 2 ^ 3 * 8 + ...` 有 80 个加数时，类型类推断由 2.95 秒降至 65 毫秒。

- [#15824](https://github.com/leanprover/lean4/pull/15824)
  修复 `dsimp` 和 `simp` 展开互结构递归函数时的错误：若调用同组另一函数的递归调用外层的 `match` 无法归约，原有证明会被详译器接受却被内核拒绝。

- [#15737](https://github.com/leanprover/lean4/pull/15737)
  修复 `fun_cases` 和 `fun_induction` 处理 `match` 时的问题，适用于目标中的另一个变量的类型依赖于判别式的情形。

- [#15813](https://github.com/leanprover/lean4/pull/15813)
  使“deprecated syntax”检查器报告此前遗漏的情况。

- [#15371](https://github.com/leanprover/lean4/pull/15371)
  扩大对递归子的主要参数作 η 展开的条件，包括 `And` 等次单元素结构体。

- [#15103](https://github.com/leanprover/lean4/pull/15103)
  在 `is_def_eq_core` 中先运行 `is_def_eq_proof_irrel`，再归约可能是证明的项。这已经是详译器采用的顺序，因此详译器无需修改。

- [#15373](https://github.com/leanprover/lean4/pull/15373)
  对未完全应用的构造子进行 η 展开。

- [#15682](https://github.com/leanprover/lean4/pull/15682)
  修复 `mkBindUnlessPure`，使延续只运行一次，避免使用 `pure ()` 时将后续内容详译两遍。

- [#15740](https://github.com/leanprover/lean4/pull/15740)
  名称解析会像对待所代表的全局声明一样处理辅助局部声明（对正在详译的定义的递归引用、`let rec` 和 `where`），语义更一致，查找也更快。

- [#15738](https://github.com/leanprover/lean4/pull/15738)
  修复结构递归定义中的 `(kernel) unknown constant` 错误：当递归调用用作 `match` 的判别式，且该 `match` 的某个分支再次递归时，现在能正确使用结构递归编译。

- [#15318](https://github.com/leanprover/lean4/pull/15318)
  为 `DiscrTree` 新增 `getEntriesWithKeys`，用于取得 `DiscrTree` 中具有指定键序列的全部条目。

- [#15710](https://github.com/leanprover/lean4/pull/15710)
  修复函数归纳和情形分析原理，适用于以命名模式匹配字面量或无实参构造子（如 `n@5` 或 `b@true`）的函数；此前内核会拒绝这些原理。

````

# 库
%%%
file := "Library"
tag := "Manual-Releases-v4_37_0-Library"
%%%

````markdown

- [#16487](https://github.com/leanprover/lean4/pull/16487)
  将单调性纳入 `Lean.Order.PredTrans` 的定义。`PredTrans.mk f h` 由函数 `f` 及 `f` 单调的证明 `h` 构造变换器；`PredTrans.apply` 应用它，`PredTrans.apply_mono` 给出其单调性。由于单调性已包含在变换器中，`WP` 类只需携带 `trans`。

- [#16497](https://github.com/leanprover/lean4/pull/16497)
  修复 `Std.Http.Header.Name.ofString?` 和 `Header.Value.ofString?` 性能差的问题。

- [#16417](https://github.com/leanprover/lean4/pull/16417)
  修复 HTTP/1.1 客户端、服务器或 URI 打印器不符合 RFC 9110、RFC 9112 或 RFC 3986 的十二处行为。

- [#16418](https://github.com/leanprover/lean4/pull/16418)
  重新实现 `IO.Process.spawn` 及 `IO.Process.Child` 的操作。这修复了各平台上的多个问题，显著加快高内存占用进程启动子进程的速度；当命令无法启动时，`spawn` 现在会抛出错误。

- [#16441](https://github.com/leanprover/lean4/pull/16441)
  凡是随后会有 `csimp` 引理的函数都标记为 `noncomputable`，确保不会运行较慢的版本。

- [#16429](https://github.com/leanprover/lean4/pull/16429)
  `Std.Http` 服务器仅根据请求头就拒绝请求时，会继续读取客户端上传的数据，再关闭连接。例如声明的请求体超过 `maxBodySize` 时返回 `413`，`Content-Length` 字段互相冲突时返回 `400`。此前客户端若仍在发送正文，可能在收到响应前遭遇连接重置。

- [#16426](https://github.com/leanprover/lean4/pull/16426)
  在 Windows 上关闭 TCP 套接字时，现在与其他平台一样，会取消所有尚未完成的写入，无论由哪个线程发起。以前对端不读取数据时，另一线程发起的写入可能一直阻止套接字关闭。

- [#16400](https://github.com/leanprover/lean4/pull/16400)
  修复 `Std.Http` 的以下问题：

  * 对 `CONNECT` 的 2xx 响应不含成帧字段或正文，并关闭连接。
  * 对所有 HTTP 版本，`Connection` 中的 `close` 优先于 `keep-alive`，并允许空列表项。
  * HTTP/1.0 请求携带 `Content-Length`；含传输编码的 HTTP/1.0 响应被处理为 500。
  * 请求目标长度上限由 `maxUriLength` 派生；过长的请求行返回 414；文件末尾的 CRLF 不会被当作第二个请求。
  * 忽略带 obs-text 的分块扩展，避免整个请求失败；分块大小的前导零不计入长度上限。
  * 提高 `URI.Config` 的默认限制，并支持解析带前导零的端口和末尾另带句点的 253 字符主机名。
  * 用户名中的 `:` 会被编码；`RequestTarget` 会去除用户信息和片段。
  * `Status.isServerError` 涵盖 600 至 999。
  * `waitShutdown` 唤醒所有等待者；流式发送响应时，读取数据量受 `maximumRecvSize` 限制。
  * 服务器提前响应后会短暂保持连接；`onFailure` 失败也会执行清理，并关闭迟到的响应体。
  * `Body.Stream.close` 保留已接收的字节；取消的 `readAll` 会抛出异常。
  本项改动使用了 AI 辅助（Claude）。

- [#16366](https://github.com/leanprover/lean4/pull/16366)
  新增 `Std.Async.Watchdog`，以单个后台定时器为一系列等待操作执行截止时间检查。若一次等待超时，则以 `.deadline` 作为原因取消 `CancellationContext`。

- [#16380](https://github.com/leanprover/lean4/pull/16380)
  HTTP/1.1 服务器会向处理器报告截断的请求体，并终止对端已停止读取的连接。新增 `Config.writeTimeout`（默认 30 秒），并为 TCP 套接字添加 `close`。

- [#16373](https://github.com/leanprover/lean4/pull/16373)
  修复 HTTP/1.1 服务器在较慢的响应写入完成后立即关闭持久连接的问题。

- [#16372](https://github.com/leanprover/lean4/pull/16372)
  修复 `Substring.Raw.splitOn` 未正确回溯的问题。

- [#16371](https://github.com/leanprover/lean4/pull/16371)
  修正 `String` 函数文档字符串中的若干拼写及事实错误。

- [#16362](https://github.com/leanprover/lean4/pull/16362)
  对 HTTP/1.0 请求也发送 HTTP/1.1 状态行；205 响应不含正文；服务器自行生成的错误响应带有 `Date` 字段和简短的 `text/plain` 说明。无法识别的方法或 `chunked` 之外的传输编码会得到 501，此前可能返回 400，或让尚未解码的请求到达处理器。

- [#16360](https://github.com/leanprover/lean4/pull/16360)
  重新设计进程输入输出的处理，涉及 `Process.output` 和 `Process.run`。

- [#16328](https://github.com/leanprover/lean4/pull/16328)
  修正 `Std.Http` 对 URI、请求目标和 `Host` 值的解析与打印，以及 `decideRedirect` 对重定向的解析和跟随。查询值可以包含 `=`；`Location: /` 重定向至根路径；打印的 URI 可以回读为同一 URI。`decideRedirect` 不再接受 `onlySafeRedirects` 和 `responseVersion` 参数。

- [#16322](https://github.com/leanprover/lean4/pull/16322)
  HTTP/1.1 服务器可在前一响应仍在写入时处理下一请求，无需等待每次套接字写入完成，流水线和持久连接请求因此约快 15% 至 30%。

- [#16358](https://github.com/leanprover/lean4/pull/16358)
  `Process.Child.kill` 根据新参数 `force` 发送 `SIGTERM` 或 `SIGKILL`。默认值为 `true`，即发送 `SIGKILL`。

- [#15532](https://github.com/leanprover/lean4/pull/15532)
  将 `Dyadic.toRat` 标记为强制转换，并为若干引理加上 `norm_cast` 属性。

- [#16282](https://github.com/leanprover/lean4/pull/16282)
  修正 HTTP/1.1 客户端和服务器的消息解析、成帧及连接处理，以及 `Std.Http` 的几处 API 问题。

- [#16080](https://github.com/leanprover/lean4/pull/16080)
  无论请求行如何分成多次读取，当请求目标超过 `maxUriLength` 时，`Std.Http` 的 HTTP/1.1 服务器都会返回 `414 URI Too Long`。此前在第 `maxStartLineLength` 字节之后、解析器执行 `maxUriLength` 检查之前结束一次读取，可能得到 `400 Bad Request`。

- [#15841](https://github.com/leanprover/lean4/pull/15841)
  `Std.Http` 的 HTTP/1.1 解析器若在分块扩展或尾部字段内结束一次读取，会等待更多输入，避免错误地拒绝消息。

- [#16258](https://github.com/leanprover/lean4/pull/16258)
  修复 `Std.Time` 无法用同一格式解析自身输出的多种情况，包括 `aaaa`（#16247）和夜间的 `B`（#16248）。`PlainDate.format` 和 `PlainDateTime.format` 会使用传入的 `locale`，时区偏移保留非零的秒数，并修正 1970 年以前的 `Month.Ordinal.toDays` 和 `PlainDate.ofWallTime`。

- [#16266](https://github.com/leanprover/lean4/pull/16266)
  以数组保存标头条目，查找时扫描该数组，使 `Std.Http.Headers` 的构造和编辑加快数倍。

- [#16079](https://github.com/leanprover/lean4/pull/16079)
  `Std.Http` 的 URI 与 Host 解析器可正确识别以 IPv4 地址开头的主机名（如 `1.2.3.4-x.example`），不再拒绝它们。

- [#16265](https://github.com/leanprover/lean4/pull/16265)
  将 HTTP 结构的编码改为原始字节数组。

- [#15892](https://github.com/leanprover/lean4/pull/15892)
  以 `String` 为键的 `URI.Query` 操作（`get`、`getD`、`find?`、`findAll`、`contains`、`erase`、`set`）按解码后的参数名查找，因而不同的合法百分号编码都能匹配。以前，表单字段 `a:b` 被浏览器编码为 `a%3Ab` 后，无法用 `"a:b"` 查询，`set` 也会添加重复参数而非替换原值。

- [#15254](https://github.com/leanprover/lean4/pull/15254)
  查询键和值中的字面 `+` 编码为 `%2B`，以区别于空格。例如收到 `a+b=1` 时，`get "a+b"` 现返回 `none`；可用 `get "a b"` 查询含空格的名称，或发送 `a%2Bb` 表示字面的加号。

- [#15323](https://github.com/leanprover/lean4/pull/15323)
  新增 `withIsExclusive a k h`。运行时它根据 `a` 是否独占调用 `k`，逻辑上等同于 `k false`，证明 `h : k true = k false` 保证两者一致。安全代码因而可以依据共享情况选择不同路径，例如仅在一个（拥有所有权的）位置引用某值时跳过缓存。

- [#16225](https://github.com/leanprover/lean4/pull/16225)
  `Core.transform` 保留未修改的应用节点之间的共享。此前其他表达式已可保留共享。

- [#16217](https://github.com/leanprover/lean4/pull/16217)
  为若干高阶 `Option` 函数添加 `wf_preprocess` 引理。

- [#15269](https://github.com/leanprover/lean4/pull/15269)
  加快位向量前导零和尾随零的计数，包括内核归约，同时保留对 `bv_decide` 的支持。此前展开这些操作的证明应改用 `BitVec.clz_eq_clzAuxRec` 或 `BitVec.ctz_eq_reverse_clz`，以取得原有定义。

- [#15265](https://github.com/leanprover/lean4/pull/15265)
  新增 `Nat.trailingZeros`，并提高 `Nat` 和 `Int` 任意精度值尾随零计数的效率，加快二进有理数的规范化。两种操作对零都返回零，`Int.trailingZeros` 与对 `natAbs` 进行自然数计数一致。

- [#16116](https://github.com/leanprover/lean4/pull/16116)
  新增 `Vector.modify`，用函数更新向量元素；索引越界时返回原向量。

- [#16119](https://github.com/leanprover/lean4/pull/16119)
  修复 `GenericFormat.parse` 拒绝或误读 `GenericFormat.format` 以相同模式写出的文本的问题，并为 `Std.Time` 的单位偏移量和 `Duration` 增加以 `Nat` 或 `Int` 标量进行 `*` 和 `/` 的操作。`O` 和 `OOOO` 可接受单独的 `GMT`；`xxxxx` 可接受无秒数的偏移；`Z`、`ZZ` 和 `ZZZ` 可接受含秒数的偏移。`PlainTime.toTime12Hour` 不再将小时错写一位（例如将 15:00 写为 `04:00:00 PM`）。使用公元前年代时，`k`、`K` 和 `y` 现在会解析为正确的小时或年份。

- [#15997](https://github.com/leanprover/lean4/pull/15997)
  `JsonNumber.toString` 在尾数为零时始终输出 `0`，与指数无关。此前指数大于 10 时会生成不合法的 JSON `0.e-k`，致使 `Json.compress` 的输出不能由 `Json.parse` 读回。

- [#15996](https://github.com/leanprover/lean4/pull/15996)
  当数组或对象的嵌套深度超过 10,000 层时，`Json.parse` 会返回解析错误，避免栈溢出并中止进程。

- [#16113](https://github.com/leanprover/lean4/pull/16113)
  `String.toList` 对字符串字面量的内核归约时间降为与长度成正比。此前用 `decide +kernel` 处理 `s.toList.length = 400` 需要约 8 秒，几千个字符的字面量就会达到内核递归上限。

- [#15160](https://github.com/leanprover/lean4/pull/15160)
  新增 `Nat.extendedGcd`，同时返回最大公约数和有符号贝祖系数，并提供正确性及化简引理。

- [#15077](https://github.com/leanprover/lean4/pull/15077)
  新增 `UInt64.mulMod`、`UInt64.powMod` 和 `UInt64.invMod?`，支持定宽模算术而不使中间乘积溢出。`powMod` 接受任意 `Nat` 指数；模数为零或输入不互质时，`invMod?` 返回 `none`。

- [#15885](https://github.com/leanprover/lean4/pull/15885)
  新增 `IO.FS.renameIfNew`，执行原子重命名；若目标已经存在，则报告错误。

- [#16099](https://github.com/leanprover/lean4/pull/16099)
  移除实例 `instInhabitedForall` 和 `instInhabitedForallOfMonad`。

- [#16095](https://github.com/leanprover/lean4/pull/16095)
  新增编译器内部使用的并查集 `Lean.UnionFind`。它按秩合并，使用路径分裂优化查找，并通过循环指针高效跟踪等价类成员。

- [#16053](https://github.com/leanprover/lean4/pull/16053)
  为 Std.HTTP 的多部分添加基准测试，涵盖编码、正文流、处理器、H1 状态机以及客户端和服务器通过 TCP 通信的行为。

- [#16022](https://github.com/leanprover/lean4/pull/16022)
  加快 `Json.compress`、`Json.pretty` 和 `Json.escape` 处理含非 ASCII 字符的字符串，输出保持一致。

- [#15952](https://github.com/leanprover/lean4/pull/15952)
  为 `Char` 补上缺少的序实例 `Min` 和 `Max`，以及相应的律。

- [#15936](https://github.com/leanprover/lean4/pull/15936)
  将 CXXFLAGS 传给 CaDiCaL 的 kitten 组件。这是升级至 CaDiCaL 3.0 后出现的需要，因为新版随附了以 C 编写的子求解器 kitten。

- [#15653](https://github.com/leanprover/lean4/pull/15653)
  修复多个使用 libuv 的系统及网络函数：

  * 若进程或组 ID 超出操作系统 ID 类型的范围，`osGetPriority`、`osSetPriority`、`osGetGroup` 和 `getGroup` 会抛出 `IO.Error.invalidArgument`，不再截断后作用于其他进程或组。`osGetGroup` 的参数从 `UInt64` 改为 `Nat`。
  * 在 Windows 上，`osGetGroup` 对所有 ID 均抛出 `IO.Error.unsupportedOperation`。
  * `osGetPasswd` 根据组 ID 本身判断组 ID 是否缺失，此前依据的是用户 ID。
  * 在大端序主机上正确转换 IPv6 地址。
  * `IPv6Addr.ofString` 会拒绝 `%` 区域后缀，不再静默丢弃。
  * `getProcessTitle` 可以返回长度不小于 512 字节的标题。在尚未初始化进程实参时（如 `lean` 可执行文件），会以 `ENOBUFS` 报错，不再耗尽内存。
  * 如果名称在首字符之后含有 `=`，`osGetenv` 会返回 `none`，不再返回该前缀所指变量的值。仍能找到 `=C:` 等 Windows 变量。
  * `IO.Process.Child.pid` 不再泄漏 `Child` 对象。
  * libuv 运行时源码不再在头文件中使用 `using namespace std`；文件内的辅助函数改用内部链接，并在所有构建中声明定时器函数。

- [#15294](https://github.com/leanprover/lean4/pull/15294)
  新增关于并集、交集是否为空的分配律引理：

  ```lean
  -- isEmpty_union_inter / isEmpty_inter_union
  ((m₁ ∪ m₂) ∩ m₃).isEmpty = ((m₁ ∩ m₃).isEmpty && (m₂ ∩ m₃).isEmpty)
  (m₁ ∩ (m₂ ∪ m₃)).isEmpty = ((m₁ ∩ m₂).isEmpty && (m₁ ∩ m₃).isEmpty)

  -- union_inter_equiv_empty_iff / inter_union_equiv_empty_iff
  ((m₁ ∪ m₂) ∩ m₃) ~m ∅ ↔ (m₁ ∩ m₃) ~m ∅ ∧ (m₂ ∩ m₃) ~m ∅
  (m₁ ∩ (m₂ ∪ m₃)) ~m ∅ ↔ (m₁ ∩ m₂) ~m ∅ ∧ (m₁ ∩ m₃) ~m ∅

  -- union_inter_eq_empty_iff / inter_union_eq_empty_iff (extensional variants)
  (m₁ ∪ m₂) ∩ m₃ = ∅ ↔ m₁ ∩ m₃ = ∅ ∧ m₂ ∩ m₃ = ∅
  m₁ ∩ (m₂ ∪ m₃) = ∅ ↔ m₁ ∩ m₂ = ∅ ∧ m₁ ∩ m₃ = ∅
  ```

- [#15562](https://github.com/leanprover/lean4/pull/15562)
  为 `List.min_findIdx_findIdx` 显式指定 `grind_pattern`，仅对不同谓词和生成层数较低的项实例化。于是，当目标对两个相同的 `List.findIdx` 项取 `min` 时，`grind` 可以终止。

- [#14753](https://github.com/leanprover/lean4/pull/14753)
  当循环度量取值于两个良基类型的积或嵌套积时，`vcgen … with finish` 现在可以证明度量递减。例如 `while` 循环将 `i` 递减并重置 `j`，使用 `.ofMeasure fun (i, j) => (i, j)` 和 `with finish` 即可关闭目标。

- [#15317](https://github.com/leanprover/lean4/pull/15317)
  新增 `Bool.and` 的依赖版本 `Bool.dand`、`Ordering.then` 的依赖版本 `Ordering.dthen`，以及依赖和非依赖版本的新引理。另增 `Decidable` 实例，便于在证明 `Ordering.dthen` 等函数的性质时进行情形分析。这些原语将用于 #14929 中新的 `BEq`、`Ord` 和 `DecidableEq` 派生处理器。

- [#15603](https://github.com/leanprover/lean4/pull/15603)
  新增 `owned_ref` 辅助类型，用来持有 Lean 对象，可省去 LibUV 代码中数百处 `lean_inc` 和 `lean_dec` 调用。

- [#15711](https://github.com/leanprover/lean4/pull/15711)
  为 `String.Slice` 添加序实例。

- [#14892](https://github.com/leanprover/lean4/pull/14892)
  重新定义 `WellFounded.fix`、`WellFounded.fixF` 和 `WellFounded.recursion`，使其不再将可达性证明消去为数据；为需要自行进行这类消去的代码添加 `Acc.rec'`、`Acc.recOn'`、`Acc.ndrec'` 和 `Acc.ndrecOn'`。不动点方程与编译结果不变，`Acc.rec` 也保持原样。可以观察到的变化是良基定义现在依赖 `Classical.choice`，`#print axioms` 会列出该公理。

- [#15598](https://github.com/leanprover/lean4/pull/15598)
  TCP 与 UDP 发送操作现在在栈上创建 `uv_buf_t` 数组；若缓冲区达到或超过 4 GiB，发送或接收会报告实参无效，不再将长度回绕至 32 位。

- [#15680](https://github.com/leanprover/lean4/pull/15680)
  将 `WPMonad.withFrameClosure` 泛化为宇宙多态。它现在接受任意宇宙中的单子 `m : Type v → Type w` 和资源 `R : Type t`，例如 `StateT (ULift.{1} Nat) Id`。

````

# 策略
%%%
file := "Tactics"
tag := "Manual-Releases-v4_37_0-Tactics"
%%%

````markdown

- [#16532](https://github.com/leanprover/lean4/pull/16532)
  加快 `simp` 处理长投影链，例如在大型嵌套归纳类型上以结构递归定义函数时，其展开定理（`f.eq_def`）的证明含有此类投影链。

- [#16507](https://github.com/leanprover/lean4/pull/16507)
  使 `vcgen [f]` 的耗时与 `f` 的汇合点数成正比。此前构造 `f` 展开方程的规约时，会对整个程序的右侧作 ζ 归约，将每个汇合点复制到所有跳转处。对于 16 个对可变变量重新赋值的连续 `if`，`vcgen +jp [chain]` 从 3.2 秒降至 28 毫秒。

- [#16525](https://github.com/leanprover/lean4/pull/16525)
  更改 `grind` 交换环求解器为化简单项式选取基方程的方式。在首项能整除该单项式的方程中，选择项数最少者，使部分问题的中间多项式更小。环测试及基准的输出不变，总指令数减少 0.5%，`grind_ring_5` 快了 9.3%。

- [#16504](https://github.com/leanprover/lean4/pull/16504)
  修复 `simp`、`grind`、`cbv`、`bv_decide`、`bv_normalize` 因 `INTERNAL PANIC: Nat.pow exponent is too big` 而中止进程的问题，涉及位宽达到 `2^32` 的 `BitVec` 字面量（如 `example (x : BitVec 5000000000) : 1#5000000000 = x := by simp`），以及将 `exponentiation.threshold` 提高到 `2^32` 以上后指数达到 `2^32` 的幂。现在这些项保持未求值，#15786 的示例已通过。

- [#16499](https://github.com/leanprover/lean4/pull/16499)
  改进 `grind` 环求解器，使它能在没有 `NoNatZeroDivisors` 实例的交换环上推出此前无法得到的等式。例如：

  ```lean
  example [CommRing α] (x y : α) (h₁ : 2*x = y) (h₂ : 3*x = y + 1) : x = 1 := by
    grobner
  ```

- [#16468](https://github.com/leanprover/lean4/pull/16468)
  新增 `epr` 策略，以位向量编码结合 `bv_decide` 解决 EPR 问题，尤其适用于 [Veil](https://github.com/verse-lab/veil) 等协议验证器。

- [#16456](https://github.com/leanprover/lean4/pull/16456)
  为基于 MBQI 的模型检查实现 Z3 风格的实例化集合。

- [#16455](https://github.com/leanprover/lean4/pull/16455)
  为 `bv_decide` 的 EPR 支持加入 Paradox 风格的子类分析，使用并查集分两步进行：
  1. 用普通并查集推断子类，同时依据语法上的正等式判据检测单调和非单调的类。
  2. 对每个具有多个语法子类的单调类，在 EPR 问题中将它实际拆分为这些子类。

- [#16453](https://github.com/leanprover/lean4/pull/16453)
  为 `bv_decide` 的 EPR 编码实现三种对称性破除模式：
  - `off` 不破除对称性，只提供最小的健全编码。每个类元素对应一个 `BitVec` 变量，除类的基数上限外没有其他约束。
  - 默认的 `simple` 要求元素 `a_i` 的位向量编码满足 `<= i`，类似于《New Techniques that Improve MACE-style Finite Model Finding》中介绍的 Paradox 对称性破除方法。
  - `full` 在 `simple` 的基础上尽可能破除对称性。若 `a_i != i`，则所有满足 `j > i` 的 `a_j` 也满足 `a_j != i`。

- [#16452](https://github.com/leanprover/lean4/pull/16452)
  为 `bv_decide` 加入基础 EPR 求解器：识别充当 EPR 类的类型参数，将其编码为位向量，再用简单的 MBQI 循环求解。后续将提供易用的顶层策略。

- [#16484](https://github.com/leanprover/lean4/pull/16484)
  若到达同一汇合点的所有跳转都为某参数传入同一个项，`vcgen +jp` 只在各跳转的析取外列出一次该参数的等式。例如许多跳转都以状态 `t` 到达时，汇合点假设变为 `s = t ∧ (d₁ ∨ … ∨ dₙ)`，各个析取项 `dᵢ` 因而都少一个等式。

- [#16414](https://github.com/leanprover/lean4/pull/16414)
  修复在 `sym =>` 中，`apply` 将元变量与含有其自身的项合一时引发的栈溢出。例如对目标 `?n = ?n * ?n` 使用 `apply Eq.refl`，此前会赋值 `?n := ?n * ?n`，现在会报告规则不适用。

- [#16346](https://github.com/leanprover/lean4/pull/16346)
  为 `vcgen` 增加配置选项 `simpMaxSteps` 和 `simpMaxDischargeDepth`，分别设置化简步骤中每次 `Sym.simp` 运行的 `maxSteps` 和 `maxDischargeDepth`，与 `register_sym_simp` 变体中的同名字段作用相同。默认值来自 `Sym.Simp.Config`。

- [#16316](https://github.com/leanprover/lean4/pull/16316)
  改进 `cbv` 处理匹配方程的方式。此前 `cbv` 遇到匹配表达式，先用 `Sym` 的定理重写机制尝试匹配器方程，不使用前提消解器，再回退到 `whnf`。现在会尝试对模式重叠假设的各实参应用 `cbv` 来消解前提。因 `Sym.simp` 尚无处理构造子单射性的化简过程，构造子模式内部的字面量仍回退到 `whnf`。

- [#16341](https://github.com/leanprover/lean4/pull/16341)
  修复 `grind` 处理 `-1 : T` 等负数时报告“linarith term has not been internalized”的内部错误，适用于 `T` 展开为 `Int`、具有有序 `IntModule` 实例但无 `CommRing` 实例的情况。

- [#16319](https://github.com/leanprover/lean4/pull/16319)
  更改 `lia`、`grind` 和 `Nat` 偏移量化简过程生成的证明，使内核不必对其中的算术原子求值。此前，目标含 `(x + 4294967295) % 4294967296` 等项时，内核会执行一元表示的 `Nat` 算术，实际上无法完成证明检查。解决 #16311。

- [#16310](https://github.com/leanprover/lean4/pull/16310)
  `vcgen` 尽量共享目标中的项，并在 `vcgen` 和 `mvcgen` 测试中设置 `sym.debug`，以便测试发现违反 `SymM` 不变式的改动。

- [#16291](https://github.com/leanprover/lean4/pull/16291)
  新增属性 `@[vcgen_rintro]`，告诉 `vcgen` 在引入目标的绑定时如何分解绑定变量，类似于固定的 `rintro` 模式。例如，使用

- [#16303](https://github.com/leanprover/lean4/pull/16303)
  恢复 #16292 之前的行为，使 `vcgen` 在程序中按原样保留 `let` 或 `have` 的值，让 `vcgen +jp` 恢复原来的速度。例如，在 `vcgen simp [Nat.zero_add]` 下，`have x := 0 + k; pure (x + x)` 仍会在验证条件中保留 `x : Nat := 0 + k`。

- [#16292](https://github.com/leanprover/lean4/pull/16292)
  当蕴涵 `pre ⊑ rhs` 的右侧以 `let` 或 `have` 开头时，`vcgen` 会越过该绑定继续处理。例如，以下规约：

- [#16298](https://github.com/leanprover/lean4/pull/16298)
  修复 `grind linarith` 对有序但无 `OrderedAdd` 实例的类型（如 `Fin n`、`BitVec w`）的 `≤` 和 `<` 事实报告“structure is not a preorder”的内部错误。例如 `(x : Fin 3) (h : x < x) : False` 现在可由 `grind_linarith` 证明，而可满足的 `(x y : Fin 3) (h₁ : x < y) (h₂ : y + 1 < x + 1) : False` 会以正常的 `grind` 失败消息结束。

- [#16297](https://github.com/leanprover/lean4/pull/16297)
  修复 `lia` 和 `grind` 为 `x % 3 ≤ 2 * x % 3 → 4 * x % 3 ≤ 2 * x % 3` 等目标生成的证明在 `eq_of_dvd_ediv` 处出现内核类型不匹配的问题。

- [#16294](https://github.com/leanprover/lean4/pull/16294)
  修复 `contradiction` 对 `h : 0 + 0 = 1` 等假设报告 `mkNoConfusion: No manifest constructors` 的内部错误。

- [#16261](https://github.com/leanprover/lean4/pull/16261)
  当目标为 `Std.Do` 三元组或蕴涵，或未导入 `Std.WP` 时，`vcgen` 会报告错误并提示如何修复。`Std.Do` 错误提示用户用 `Std.WP` 的定义重述目标，并在缺少导入时添加 `import Std.WP`。

- [#16280](https://github.com/leanprover/lean4/pull/16280)
  `vcgen` 可以在验证条件中重写判别式为字符串字面量的 `match`，例如将 `match "done" with | "start" => False | "done" => True | _ => False` 归约为 `True`。

- [#16264](https://github.com/leanprover/lean4/pull/16264)
  修复基于 `Sym.simp` 的算术规范化器处理特征为 `1` 的类型（如 `Fin 1`）时的内核错误。现在会保留这些类型的原始表示。

- [#16263](https://github.com/leanprover/lean4/pull/16263)
  修复在 `Int8`、`Int16`、`Int32` 和 `Int64` 上对 `x = 1 → -x = -1` 等目标使用 `grind.debug` 时，`checkEqc` 中触发的 panic。

- [#16226](https://github.com/leanprover/lean4/pull/16226)
  `bv_normalize` 现在使用 `BitVec.cast_eq` 作等式重写，显式消去 `BitVec.cast`，不再用 `rfl`。Michael Tautschnig 指出，用 `rfl` 消去会迫使内核对被转换的项求值，成本可能很高。

- [#16181](https://github.com/leanprover/lean4/pull/16181)
  更改 `vcgen`：`reduceHead?` 会替换项首已赋值的元变量并作 β 归约，`instantiateGoal?` 用它归约蕴涵的首部。若目标右侧首部之下含有未赋值元变量，就不必每一步都实例化整个右侧。
  此外，将 `match` 后置条件应用于构造子时，每个合取项各产生一个验证条件，因此这类目标的 `case vcN` 标签会重新编号。

- [#16241](https://github.com/leanprover/lean4/pull/16241)
  修复 `sym =>` 中若干策略在目标提及后来才赋值的元变量时失败或没有进展的问题。赋值可能来自 `apply` 或兄弟目标的求解。受影响的有 `intro`、`apply`、`simp`、`dsimp`、`let_to_have`、`lift_lets` 以及局部实例注册。

- [#16222](https://github.com/leanprover/lean4/pull/16222)
  增量求解时，CaDiCaL 通过 Lean 的 `BaseIO Bool` 回调决定是否终止，无需再启动额外线程以便在超时时杀死求解进程。

- [#16069](https://github.com/leanprover/lean4/pull/16069)
  为 bv_decide 引入通用增量位向量求解器。目前用于 CEGAR 循环的 BitVec 部分，之后还可用于其他场景。

- [#16212](https://github.com/leanprover/lean4/pull/16212)
  修复 `vcgen +jp` 处理嵌在另一汇合点分支中的汇合点时的问题。此前会报告“vcgen +jp: unexpected binder”或“vcgen +jp: missing witness”。

- [#16221](https://github.com/leanprover/lean4/pull/16221)
  在增量模式下禁用 CaDiCaL 的 lucky 阶段。它会在每次增量求解开始时遍历整个问题，尝试全真或全假的赋值；连续执行多次增量求解时，这会产生二次开销。

- [#16102](https://github.com/leanprover/lean4/pull/16102)
  将 `simp` 和 `grind norm` 使用的格化简加入 `@[vcgen_simp]` 集合，使 `vcgen` 在载体 `Prop` 上使用 `∧`、`∨`、`∃`、`∀`、`→` 来表述验证条件，分别替代 `⊓`、`⊔`、`⨆`、`⨅`、`⊑`。若等式已唯一确定上确界的索引，化简集也会消去它。例如前置条件为 `fun s => s = 3` 时，后置条件 `fun _ s => ⨆ n : Nat, ⌜s = n⌝ ⊓ ⌜n < 5⌝` 不留下验证条件，而 `fun _ _ => ⨆ n : Nat, ⌜n < 5⌝` 留下 `∃ n, n < 5`。

- [#16216](https://github.com/leanprover/lean4/pull/16216)
  缩小 `vcgen +jp` 的汇合点假设。对于修改状态的两个连续 `if`，第二个汇合点假设现为 `b 0 = true ∧ s = s₀ + 1 ∨ ¬b 0 = true ∧ s = s₀ + 2`，此前它还包含第一个 `if` 结果的等式 `x = (PUnit.unit, s₀ + 1).fst`。

- [#16192](https://github.com/leanprover/lean4/pull/16192)
  `vcgen` 在将假设引入局部上下文前，先实例化假设类型中已赋值的元变量，从而增加 Sym 项的共享，使 `vcgen` 的行为更可靠。

- [#16207](https://github.com/leanprover/lean4/pull/16207)
  修复使用新规范化器（`backward.grind.normalizer false`）的 `grind` 在局部上下文包含 `let` 变量时出现的 panic 和内核错误，例如在 `(h : a * b = c) : let x := a * b; x = c` 上执行 `intro x` 后。

- [#16204](https://github.com/leanprover/lean4/pull/16204)
  修复 `grind` 无法证明同时含 `Nat` 与 `Int` 到同一环的强制转换的目标（如 `(m : Int) (k : Nat) (h : m = k) : (m : R) = (k : R)`）的问题。使用新规范化器（`backward.grind.normalizer false`）时同样影响写成 `(m : R) = ((k : Int) : R)` 的目标，因为规范化器会将 `((k : Int) : R)` 重写为 `(k : R)`。

- [#16203](https://github.com/leanprover/lean4/pull/16203)
  `Sym` 现在能处理 `let` 与 `have` 声明。反向规则（`sym => apply`、`vcgen` 的规约与展开规则）在新目标中保留假设里的 `have`，避免在每个使用位置复制值。匹配与合一会展开目标中的 `let` 和 `have`，而不再失败或报告“unexpected let-declaration term”。因此 `vcgen +jp [f.eq_def]` 可以共享 `f` 的汇合点；有 `n` 个连续 `if` 时只产生 2 个目标，此前是 2ⁿ⁺¹ 个（#16122 的一部分）。程序中的 `have` 可能以 let 变量的形式出现在验证条件中。

- [#16199](https://github.com/leanprover/lean4/pull/16199)
  为 bv_decide 对布尔子结构的位展开增加缓存。此前虽已在位和 AIG 层面缓存结果，仍会反复遍历表达式。以往问题主要由 BitVec 表达式构成，这个开销尚不明显。

- [#16193](https://github.com/leanprover/lean4/pull/16193)
  修复 `grind` 处理带重叠模式的 `match` 表达式时的内核错误，发生在判别式中的字面量与模式变量相遇时。例如 `p (3, false)`，其中 `p` 由 `match s with | (_, true) => 0 | _ => 1` 定义。

- [#16167](https://github.com/leanprover/lean4/pull/16167)
  修复环 `R`（如 `ZMod n`）中已知事实蕴含 `m = k`、但 `lia` 未能推出它时，`grind` 无法证明 `(m : R) = (k : R)` 的问题。例如由 `m ≤ k`、`k ≤ m + 1` 和 `2 ∣ k - m` 可推出该等式。这修复了 #16161 引入的 Mathlib 回退。

- [#16165](https://github.com/leanprover/lean4/pull/16165)
  `Sym.Arith` 使从 `Nat` 和 `Int` 出发的转换穿过 `+`、`*` 和指数字面量的幂；对于 `Int`，还可穿过 `-`、取负及从 `Nat` 出发的转换。因此，启用 `arith` 的 `Sym.simp` 和 `grind` 的规范化器均可证明 `(m + n) • x = m • x + n • x`、`((m * n : Nat) : R) = ((n * m : Nat) : R)`。`Nat` 的截断减法、除法和取余仍作为原子处理。

- [#16164](https://github.com/leanprover/lean4/pull/16164)
  修复 `sym => dsimp` 在 `sym => simp` 能迅速处理的大型深嵌套项上超时的问题。

- [#16163](https://github.com/leanprover/lean4/pull/16163)
  `Sym.simp` 现在会归约判别式为值（如 `String`、`Nat` 或 `Char` 字面量）的 `match`，例如 `match "b" with | "a" => 1 | "b" => 2 | _ => 3`。这也影响 `sym => simp` 和基于 `Sym.simp` 的 `grind` 规范化器，此前它们会保留这些项。

- [#16162](https://github.com/leanprover/lean4/pull/16162)
  修复 `Sym` 对宇宙变量首次出现在 `max` 层级内的定理的模式匹配，影响 `sym` 模式中使用它的 `Sym.simp`、`Sym.dsimp` 和 `apply`。例如，`β : Type (max v w)` 时用 `id_prod {α : Type u} {β : Type v} (p : α × β) : @id (α × β) p = p` 重写 `@id (α × β) p`。此前匹配器逐个拆分 `max` 的实参猜测宇宙变量，后来遇到需要不同赋值的 `Prod.{u, v}` 等位置就会失败。

- [#16161](https://github.com/leanprover/lean4/pull/16161)
  修复 `grind` 的基于模型的理论组合对 `Nat` 项（如 `3 * x`、`x / 3` 和 `x % 3`）在 `x = y` 上进行无用拆分的问题。此前只识别 `Int` 数值，因而误将这些项视为非线性。

- [#16159](https://github.com/leanprover/lean4/pull/16159)
  基于 `Sym.simp` 的 `grind` 规范化器现在能处理域中字面整数指数的幂。例如 `2 ^ (-1 : Int)` 变为 `2⁻¹`，`a ^ (2 : Int)` 变为 `a ^ 2`，并参与多项式规范化。旧实现只会在 `⁻¹` 或 `/` 内对数值的幂求值。

- [#16158](https://github.com/leanprover/lean4/pull/16158)
  修复 `Sym` 的宇宙层级合一：此前可能将层级元变量赋值为包含自身的层级，导致栈溢出；也可能覆盖已有赋值，使证明残留宇宙元变量。

- [#16157](https://github.com/leanprover/lean4/pull/16157)
  修复 `grind` 使用 `Sym.simp` 规范化器处理非零特征的域中含 `/` 的目标的问题。例如在 `[Field α] [IsCharP α 7]` 上，`a / c = b → b = a * c⁻¹` 现在与旧实现一样可以关闭。

- [#16156](https://github.com/leanprover/lean4/pull/16156)
  `Sym.simp` 算术规范化器供 `sym => simp` 和基于 `Sym.simp` 的 `grind` 规范化器使用。对于 `2 ^ 64` 或 `a + (2 + 3)` 中的 `2 + 3` 等闭 `Nat`、`Int`、`Rat` 子项，现在用 `rfl` 证明其值，省去环反射证书，缩短内核检查时间。

- [#16152](https://github.com/leanprover/lean4/pull/16152)
  将每次 `grind` 和 `lia` 调用的固定开销减少约 25 微秒。

- [#16147](https://github.com/leanprover/lean4/pull/16147)
  将 `grind` 的 `splits` 选项替换为 `branches`，限制整个证明搜索所能产生的分支数（默认 1024）。此前 `grind`、`lia` 等策略在一条路径上最多拆分 9 次，即使证明很小，也会因一串廉价拆分而失败。例如 `x ≤ 0 ∨ 100 ≤ x ∨ x = 2 ∨ x = 4 ∨ … ∨ x = 36` 的各个析取项虽能立即驳倒，仍需连续拆分 17 次。现在默认配置即可证明这类目标，同时拆分总量仍有上限。

- [#16143](https://github.com/leanprover/lean4/pull/16143)
  `lia` 和 `grind` 现在直接断言析取中每一项都满足的线性界限，省去情形拆分。例如 `(b = true ∧ y = x + 1) ∨ (b = false ∧ y = x + 2)` 蕴含 `x + 1 ≤ y` 和 `y ≤ x + 2`。`vcgen +jp`（#16122）产生的目标对每个汇合点带有一个此类析取。此前 `lia` 遍历全部 2ⁿ 种情况，到 `n ≥ 10` 时触及 `splits` 上限；现在耗时与 `n` 成正比。

- [#16141](https://github.com/leanprover/lean4/pull/16141)
  修复 `grind` 处理类型仅在等价图意义下相等的项时的指数级退化。例如 `Fin (a.set! i v).size` 与 `Fin a.size`，或数组访问的边界证明 `j < (a.set! i v).size` 与 `j < a.size`。

- [#16131](https://github.com/leanprover/lean4/pull/16131)
  加快 `rw` 及其他基于 `kabstract` 的策略处理带共享子项的目标。

- [#16130](https://github.com/leanprover/lean4/pull/16130)
  `rw` 只对动机中依赖被重写位置的部分进行类型检查，从而更快处理大型目标。

- [#16129](https://github.com/leanprover/lean4/pull/16129)
  加快 `grind` 在含有许多嵌套情形拆分的目标上的运行。构造一次拆分的证明时，不再遍历下层拆分的证明。

- [#16124](https://github.com/leanprover/lean4/pull/16124)
  修复 `sym =>` 中两个 `have` 或 `let` 表达式只有类型不同时产生的内核错误“loose bound variables”。

- [#16118](https://github.com/leanprover/lean4/pull/16118)
  bv_decide 现在支持命题变量，即使没有将其包装为 `decide p = true`。

- [#16106](https://github.com/leanprover/lean4/pull/16106)
  `vcgen` 现在会消解化简集中条件定理的前提。化简集（`@[vcgen_simp]` 和 `vcgen simp [...]`）用 `Sym.Simp.dischargeSimpSelf` 作为重写的前提消解器。
  例如 `Mem.loadInt_storeInt (hw : n ≤ 2 ^ w) : (m.storeInt a n v).loadInt a n = some (Int.ofBytes (Int.toBytes n v))`。在调用处，若 `n` 和 `w` 均为字面量，闭项求值即可证明 `8 ≤ 2 ^ 64`。

- [#16114](https://github.com/leanprover/lean4/pull/16114)
  修复 `grind` 交互模式下 `lia` 关闭 `cases_next` 的子目标时报告 `unknown free variable` 的问题，例如 `grind => cases_next; all_goals finish`。

- [#16112](https://github.com/leanprover/lean4/pull/16112)
  修复结构体 η 等价导致 `grind` 报告“term has not been internalized”的内部错误。

- [#16094](https://github.com/leanprover/lean4/pull/16094)
  `vcgen` 用 `t` 代入 `x` 后，如果其他假设都不提及 `x`，就省去提升的等式 `x = t`。该等式已不提供额外信息，因此不再出现在验证条件中。例如，对于抛出 `"x"`、以 `fun e => e = "x" ∨ e = "y"` 为后置条件的程序，以前的验证条件是

- [#16093](https://github.com/leanprover/lean4/pull/16093)
  允许 `@[frameproc]` 指定一个定理 `framesThm?`，证明对任意程序 `x`、框架 `F` 和守卫 `P` 都有 `WP.Frames op x F P`。`vcgen` 用该定理消解各个带框架调用的框架条件，使其不再成为验证条件。

- [#16092](https://github.com/leanprover/lean4/pull/16092)
  `try?` 现在会将达到最大递归深度的候选策略视为失败，与达到心跳上限时相同，不再中止整个尝试。例如对量化 `UInt64` 的目标运行 `impossible by decide` 会达到递归上限，此前这会令整个 `try?` 调用失败。

- [#16085](https://github.com/leanprover/lean4/pull/16085)
  减少许多项由固定偏移关联时 `grind` 在序求解器中花费的时间，例如有序环中的数值。添加 `n` 个数值的耗时从关于 `n` 的三次降为二次。例如在 `Int` 上含 300 个 `yₖ = k` 假设的目标从 1.86 秒降至 0.44 秒。

- [#16075](https://github.com/leanprover/lean4/pull/16075)
  `grind` 在未启用 `+verbose` 时也会列出达到的阈值，并以用户可以调高的配置项显示。例如 `lia` 会报告 `` `lia` has failed after reaching the threshold `(splits := 9)`, use `+verbose` to obtain diagnostic information ``。适用于 `instances`、`ematch`、`splits`、`gen`、`ringSteps`、`liaSteps` 和所有基于 `grind` 的策略，包括 `lia`、`grind_order`、`grind_linarith`、`grobner`。

- [#16073](https://github.com/leanprover/lean4/pull/16073)
  缩短未使用 `+verbose` 时 `grind` 的错误消息。不再打印失败目标，而是显示 `` `<tactic>` has failed, use `+verbose` to obtain diagnostic information ``；`<tactic>` 是实际调用的策略（如 `lia`、`grind_order`、`grind_linarith`、`grobner` 或 `sym`），不再一律显示 `grind`。使用 `+verbose` 时仍会报告目标与诊断信息，标题同样显示实际调用的策略。

- [#16072](https://github.com/leanprover/lean4/pull/16072)
  修复同时使用 `Function.Injective` 假设和情形拆分时，`grind` 在 `mkCongrDefaultProof` 中触发的 panic（#16059）。

- [#16056](https://github.com/leanprover/lean4/pull/16056)
  修复 `grind?` 和 `finish?` 从生成的脚本中删除拆分步骤的问题：证明本身可能没有使用该拆分，但脚本后续步骤依赖它，例如 E 匹配用到拆分引入的项。此前脚本无法重放，`grind?` 也会从 `grind only` 建议中漏掉定理。

- [#16050](https://github.com/leanprover/lean4/pull/16050)
  修复 `grind?` 为某个拆分分支生成 `· done` 步骤的问题。若 `grind` 在引入假设时已关闭该分支，这一步就无法重放，并导致 `grind?` 从 `grind only` 建议中漏掉定理。

- [#16057](https://github.com/leanprover/lean4/pull/16057)
  `grind?` 现在先验证每条策略建议。以前只检查生成的 `grind =>` 脚本，即使检查失败仍会建议。不能关闭目标的候选现在列入警告；若都不能成功，`grind?` 建议使用原配置和参数的 `grind`。`try?` 展示的 `grind only` 建议也经过同样检查。

- [#16054](https://github.com/leanprover/lean4/pull/16054)
  修复 `grind?` 建议的 `grind only [...]` 超出 `ematch` 轮数限制而失败的问题。拆分情形会重置轮数计数器，所以原搜索可能执行更多轮，再从脚本中删去证明未用到的拆分。现在若生成的脚本在两次拆分间所需轮数超限，建议会设置 `ematch` 上限，例如 `grind (ematch := 6) only [...]`。

- [#16052](https://github.com/leanprover/lean4/pull/16052)
  修复 `thm` 已注册为 `grind` 定理时，`instantiate only [!thm]` 忽略 `!` 修饰符，错误使用已注册模式而非最小可索引模式的问题。此前含 `!thm` 的脚本无法重放，`grind?` 的 `grind only` 建议也会漏掉 `thm`。

- [#16051](https://github.com/leanprover/lean4/pull/16051)
  修复 `grind?` 和 `finish?` 漏掉 `ring`、`lia` 等求解步骤的问题。这些步骤虽未关闭目标或传播事实，但后续步骤可能依赖其进展，导致脚本无法重放，也使 `grind?` 在 `grind only` 建议中漏掉定理。

- [#16048](https://github.com/leanprover/lean4/pull/16048)
  修复局部变量被遮蔽时 `grind?` 生成的脚本选错拆分的问题，此前也会使 `grind only` 建议漏掉定理。

- [#16042](https://github.com/leanprover/lean4/pull/16042)
  修复 `grind?` 在 `grind only` 建议中漏掉 `[grind inj]` 定理、导致粘贴后执行失败的问题。

- [#16041](https://github.com/leanprover/lean4/pull/16041)
  修复作用域内有 `#` 前缀记法时，`grind only [...]` 中 `#c0c6` 等锚点被解析为项、使 `grind?` 的建议失败的问题。要将 `#` 记法应用于十六进制标识符，可以加括号，例如 `grind only [(#ab)]`。

- [#16040](https://github.com/leanprover/lean4/pull/16040)
  修复 `instantiate only [...]` 从不触发用 `grind_pattern ... where guard ...` 注册的定理实例的问题，此前会使 `grind?` 的建议漏掉此类定理。

- [#15961](https://github.com/leanprover/lean4/pull/15961)
  `vcgen` 会化简产生的验证条件，以及途中的假设和程序状态。默认使用标有 `@[vcgen_simp]` 的定理，并对 `41 + 1` 等闭项求值，因此 `(a, b).snd = 7` 变为 `b = 7`，条件求值为 `False` 的分支立即关闭。`vcgen simp [thm, h, *]` 可为一次调用添加定理，取代 `simplifying_assumptions [...]`；用 `vcgen -simp` 关闭化简。

- [#15999](https://github.com/leanprover/lean4/pull/15999)
  当变量较少时，显著降低内核检查 `Sym.simp` 算术规范化及 `grind` 环求解器证明的开销。多项式恒等式改为在一点求出两侧的值进行检查，无需内核将两侧规范化。

- [#15995](https://github.com/leanprover/lean4/pull/15995)
  以自然数打包多项式中的单项式（新文件 `Init/Grind/Ring/Packed.lean` 中的 `Grind.CommRing.PPoly`），降低内核检查 `Sym.simp` 的算术正规形、恒等式和 `grind` 的 Gröbner 链的开销。

- [#15990](https://github.com/leanprover/lean4/pull/15990)
  大幅降低内核检查 `Sym.simp` 对大型乘积（如 `(a + b + c + d + e) ^ 7 = (a + b + c + d + e) ^ 3 * (a + b + c + d + e) ^ 4`）的算术规范化的开销。

- [#15988](https://github.com/leanprover/lean4/pull/15988)
  降低内核检查 `Sym.simp` 算术关系和恒等式的开销。

- [#15986](https://github.com/leanprover/lean4/pull/15986)
  大幅降低内核检查 `Sym.simp` 对长和式及大型多项式的算术规范化的开销。

- [#15984](https://github.com/leanprover/lean4/pull/15984)
  加快内核检查 `Sym.simp` 的 `arith` 化简过程生成的证书，并为该过程添加基准测试。

- [#15983](https://github.com/leanprover/lean4/pull/15983)
  降低内核检查 `cutsat` 证明以及 `grind` 用于规范化假设的 `simp +arith` 步骤的开销。在 `lia` 基准测试中，内核检查开销降低 38% 至 46%。

- [#15981](https://github.com/leanprover/lean4/pull/15981)
  降低内核检查 `grind` 的半环、域和 `linarith` 证明的开销。将原先通过 `brecOn`、结构递归或派生的 `BEq` 实例执行归约的定义替换为基于递归子的定义。

- [#15967](https://github.com/leanprover/lean4/pull/15967)
  `lia`、`grind` 和 `Sym.simp` 的 `arith` 化简过程在 `Sym.Arith` 分类时从表中查询 `Int` 和 `Nat` 的代数结构，省去类型类解析。此前每个 `grind` 目标都重新对这些类型分类，产生约 20 次无法跨目标复用实例缓存的查询。

- [#15970](https://github.com/leanprover/lean4/pull/15970)
  大幅降低内核检查 `grind ring` 证明的开销，尤其是较长的 Gröbner 基推导。

- [#15969](https://github.com/leanprover/lean4/pull/15969)
  `grind` 对每个不同单项式和系数的表达式只构造一次，从而缩小环证明。

- [#15944](https://github.com/leanprover/lean4/pull/15944)
  加快内核检查 `grind` 与 `Sym.simp` 产生的环及域证书。

- [#15943](https://github.com/leanprover/lean4/pull/15943)
  内核检查 `grind` 环求解器及 `Sym.simp` 算术规范化器证书的速度约提高一倍；另在 `tests/ring_perf` 下添加相应的基准测试。

- [#15934](https://github.com/leanprover/lean4/pull/15934)
  优化字面量识别，并改进 `grind` 对有理数字面量和有符号定宽整数字面量的支持。

- [#15926](https://github.com/leanprover/lean4/pull/15926)
  让 `grind` 及 `lia` 等变体只调用配置启用的求解器。各求解器扩展声明启用条件，`grind` 每次运行只计算一次启用列表，不必调用全部求解器再分别检查标志。

- [#15924](https://github.com/leanprover/lean4/pull/15924)
  加快 `lia` 处理含有 `a / k` 或 `a % k` 且 `k` 为数值的目标。

- [#15922](https://github.com/leanprover/lean4/pull/15922)
  `grind` 和 `lia` 在规范化项时，直接使用 `OfNat Int n`、`OfNat Nat n` 以及 `Int`、`Nat` 上 `≤`、`<`、`=` 的 `Decidable` 核心实例，无需运行类型类解析。

- [#15917](https://github.com/leanprover/lean4/pull/15917)
  加快内核检查其余 `lia` 证书，包括整除性约束、Cooper 消解与常量折叠。此前通过 `match`、`decide` 或步数预算展开的运算，现在使用基于递归子的实现。接收用户假设的定理以 `Expr.denote_k` 陈述假设，使匹配假设时无需展开 `Expr.denote`。`Init.Data.Int.Kernel` 增添了 `-`、`/`、`%`、`^`、`natAbs`、`toNat`、`gcd`、`lcm` 和 `bmod` 的相应实现。

- [#15914](https://github.com/leanprover/lean4/pull/15914)
  `lia` 不再将为 `a / k`、`a % k` 推出的线性事实送入基于 `simp` 的预处理器。这些事实是线性组合，`lia` 自身就会规范化它们。

- [#15912](https://github.com/leanprover/lean4/pull/15912)
  `grind` 的 `markNestedSubsingletons` 预处理步骤复用核心的已实例化常量类型缓存，不再对每个应用的头部重新实例化其类型。

- [#15913](https://github.com/leanprover/lean4/pull/15913)
  修复 `grind` 忽略 `∀ n, v = f n → False` 等假设的问题，其中 `f n` 不是模式。此前等价写法 `∀ n, ¬ v = f n` 可以工作。

- [#15911](https://github.com/leanprover/lean4/pull/15911)
  加快内核检查 `lia` 证书。证书现在对用递归子编写的多项式规范化及 `Int` 算术版本求值，无需内核展开 `match` 和结构递归。可复用的 `Int` 实现位于新模块 `Init.Data.Int.Kernel`。

- [#15910](https://github.com/leanprover/lean4/pull/15910)
  `simp_arith`、`grind` 和 `lia` 使用的 `Nat` 和 `Int` 线性约束解析器会先确认比较在 `Nat` 或 `Int` 上，再检查其实例。此前 `Simp.Arith.Nat.ToLinear.toLinearCnstr?` 匹配 `LE.le _ i a b` 并对所有比较调用 `DefEq.isInstLENat i`，导致每次 `Int` 比较都对 `instLENat` 执行一次失败的 `isDefEqI`。`Simp.Arith.Int.ToLinear.leCnstr?` 和 `dvdCnstr?` 对 `Nat` 比较亦有同一问题。

- [#15909](https://github.com/leanprover/lean4/pull/15909)
  修复外层合并完成后才收到内层子项构造子时，`grind` 漏掉 `match` 表达式条件的问题。例如给定 `h : ∀ n, v = .lit (.nat n) → False`，以前 `grind` 只能在依次得到 `l = .nat m` 和 `v = .lit l` 时关闭目标。同一问题也会阻止 `match` 方程的条件成立，例如若 `f` 的分支为 `.lit (.nat _) => 1 | _ => 2`，情形拆分给出 `v = .lit l` 和 `l = .str s`，本应有 `f v = 2`。

- [#15906](https://github.com/leanprover/lean4/pull/15906)
  将 `grind` 的 `verbose` 默认值改为 `false`，也适用于 `lia`、`cutsat`、`grind_linarith`、`grind_order` 和 `grobner`。失败时仅显示剩余目标和提示 `use `+verbose` to obtain diagnostic information`。此前收集和打印诊断信息约占简单但失败的 `lia` 目标耗时的 38%。

- [#15905](https://github.com/leanprover/lean4/pull/15905)
  `lia`（cutsat）现在只在保存约束的目标中证明一次该约束，不再在每个后续分支重复证明。对包含大量 `grind` 情形拆分的目标，`lia` 的详译速度最高提升至 2.8 倍，内核检查最高提升至 200 倍。

- [#15891](https://github.com/leanprover/lean4/pull/15891)
  修复 `vcgen` 在 `set_option sym.debug true` 下的 panic，发生在 `vcgen` 代入形如 `x = t` 的前置条件时。

- [#15884](https://github.com/leanprover/lean4/pull/15884)
  基于 `Sym.simp` 的 `grind` 规范化器（`backward.grind.normalizer := false`）像旧实现使用 `Nat.reduceSubDiff` 那样，消去 `Nat` 减法两侧的公共部分：`n + 1 - 1` 变为 `n`，`n + 2 - 1` 变为 `n + 1`，`3 - (n + 1)` 变为 `2 - n`。公共单项式也被消去，因此 `n + k - k` 变为 `n`，`x * y + 3 - (x * y + z + 1)` 变为 `2 - z`。

- [#15874](https://github.com/leanprover/lean4/pull/15874)
  修复 `(p && p && q) = (p && q)` 等目标在 `checkEqc` 中触发的 `grind.debug` 不变式错误。

- [#15873](https://github.com/leanprover/lean4/pull/15873)
  修复闭 `Rat` 算术（如 `(3 : Rat) * 2 = 6`）导致的 `grind.debug` 内部错误。

- [#15872](https://github.com/leanprover/lean4/pull/15872)
  修复同一字面量出现在定义相等但语法不同的类型上时，`grind` 生成内核拒绝的证明（`decide (1 = 1) = false`）的问题。例如 `@[implicit_reducible] def w : Nat := 32` 下的 `(1 : BitVec w)` 和 `(1 : BitVec 32)`。

- [#15862](https://github.com/leanprover/lean4/pull/15862)
  修复 `HEq` 事实两侧为 `BitVec`、`UInt8` 或 `Fin` 等式的证明时，`grind` 报告“term has not been internalized”的内部错误，例如 `p : a = 1` 时的 `p ≍ True.intro`。`grind` 对证明作为判别式的 `match` 进行拆分时也会生成此类事实。

- [#15860](https://github.com/leanprover/lean4/pull/15860)
  修复 `BitVec` 位宽或 `Fin` 界限为定义时 `grind` 中的内核错误，例如 `def W : Nat := 4` 时的 `x : BitVec W`。

- [#15854](https://github.com/leanprover/lean4/pull/15854)
  修复 `grind?` 建议的 `grind only [...]` 丢弃证明用到的前提，且生成的策略脚本不能关闭目标的问题。当多个拆分候选只在隐藏变量上有别时就可能发生，例如函数外延性引入的 `w✝`。

- [#15852](https://github.com/leanprover/lean4/pull/15852)
  修复 `grind` 为含异构算术应用的目标生成证明时的内核类型错误，例如 `c : Nat`、`xs : Vector Nat n` 时的 `c * xs`。

- [#15851](https://github.com/leanprover/lean4/pull/15851)
  修复 `grind` 在 `match` 表达式的条件引用循环等价类中的项（如 `as = a :: as`）时的栈溢出。

- [#15850](https://github.com/leanprover/lean4/pull/15850)
  修复目标涉及特征为 `1` 的环（如 `Fin 1`）时，内核拒绝 `grind` 生成的证明的问题。在这种环中，不等关系现在会直接关闭目标。

- [#15847](https://github.com/leanprover/lean4/pull/15847)
  修复 `((n - m : Nat) : Int)` 等转换在 `grind.debug` 中触发“`internalize` reached an application whose arguments are still being internalized”的内部错误。

- [#7942](https://github.com/leanprover/lean4/pull/7942)
  升级至 CaDiCaL 3.0.1。仓库中的基准测试有快有慢，SMT-LIB 上的测量总体有所改善：
  ```
   config                 status  total  solved    sat  unsat   best  timeout  memout  error  uniq  dis   time_cpu      memory
   no_kernel_new_cadical  ee      46191   45195  17882  27313  17892      595     395      6     0    0  1077161.8  17933756.1
   kernel_new_cadical     ee      46191   45159  17890  27269   5220      642     380     10     7    0  1245494.4  27242333.1
   no_kernel_old_cadical  ee      46191   45141  17827  27314  18892      664     381      5    11    0  1187605.0  18032921.3
   kernel_old_cadical     ee      46191   45097  17833  27264   3950      715     367     12     3    0  1366219.3  27300968.9

  ```

- [#15838](https://github.com/leanprover/lean4/pull/15838)
  当等式的系数均非单位时，`lia` 采用 Omega 测试的方式消去等式，取代按最小系数缩放的已解形式。这样，`/` 和 `%` 定义产生的等式链不再导致系数高达数千的界限以及同样多分支的 Cooper 拆分。

- [#15837](https://github.com/leanprover/lean4/pull/15837)
  修复 `lia` 搜索模型时的 panic：若界限提及首次拆分后才创建的变量，收紧界限时不应以该变量索引第 0 层快照的整除性约束。

- [#15836](https://github.com/leanprover/lean4/pull/15836)
  修复 `grind` 的内部错误（用不同类型的项调用 `mkEqProof`），以及通过 `HEq` 合并的等价类中漏掉求解器等式的问题，例如通过 `cast` 关联的 `Fin n` 与 `Fin m` 项。

- [#15835](https://github.com/leanprover/lean4/pull/15835)
  `lia` 会重新排列变量，避免枚举分支极多的 Cooper 拆分，解决了三段式计数器递增等此前需要 `2^32` 路拆分的目标。

- [#15833](https://github.com/leanprover/lean4/pull/15833)
  修复 #15827 引入的回退：未经收紧的界限已能一次驳倒所有情况时，`lia` 仍会枚举 Cooper 拆分的全部分支。

- [#15832](https://github.com/leanprover/lean4/pull/15832)
  `liaSteps` 也限制 `lia` 中 Cooper 拆分及不等式拆分所枚举的情形数，过长的枚举会在阈值处停止，不再生成内核拒绝的证明。

- [#15831](https://github.com/leanprover/lean4/pull/15831)
  修复 `grind` 的 `lia` 模型搜索中的 panic 和无限循环。

- [#15830](https://github.com/leanprover/lean4/pull/15830)
  修复 `lia` 在整数项或不等式出现在依赖位置、`grind` 预处理器无法规范化它们时的内核错误及证明遗漏。

- [#15829](https://github.com/leanprover/lean4/pull/15829)
  修复 `grind` 证明含绑定变量的项之间的等式时发生的内核和内部错误，例如用 `grind [f]` 展开的函数的前置条件。

- [#15827](https://github.com/leanprover/lean4/pull/15827)
  `lia` 可证明含大模数整除约束的目标（如 `65536 ∣ 10 * x ⊢ 32768 ∣ x`），无需对每个剩余类作一次 Cooper 拆分。

- [#15826](https://github.com/leanprover/lean4/pull/15826)
  修复 `lia` 的有理数模型搜索在整除约束上循环并耗尽 `liaSteps` 的问题。

- [#15825](https://github.com/leanprover/lean4/pull/15825)
  修复数值写作 `OfNat.ofNat 4` 时，`grind` 产生内核拒绝的证明（`decide (4 = 4) = false`）的问题。

- [#15823](https://github.com/leanprover/lean4/pull/15823)
  修复同一 `Float` 或 `Float32` 值有多种写法（如 `2` 和 `2.0`）时，`grind` 产生内核拒绝的证明的问题。

- [#14398](https://github.com/leanprover/lean4/pull/14398)
  实现 `vcgen +jp`，使 `if` 或 `match` 后的代码只验证一次。不带 `+jp` 时，`vcgen` 将该代码复制到各分支，连续 `k` 次拆分会得到 `2ᵏ` 份代码和验证条件。使用 `+jp` 后，验证条件生成量随 `k` 线性增长。共享代码的验证条件会得到一个假设，描述各分支结束时已知的事实，例如 `(n > 0 ∧ x = 1) ∨ (¬n > 0 ∧ x = 2)`。

- [#15819](https://github.com/leanprover/lean4/pull/15819)
  修复 `grind` 合并常函数之间的等式、且某个等价类含有多个 lambda 时的内核错误。

- [#15812](https://github.com/leanprover/lean4/pull/15812)
  修复 `lia` 处理对同一 2 的幂混合使用 `/` 和 `%` 的目标时的失败。例如 `t % 64 ≤ (64 * t + y) % 4096 / 64`，此前 `omega` 能证明它，但 `lia` 会耗尽 `liaSteps`。

- [#15804](https://github.com/leanprover/lean4/pull/15804)
  新增 `grind` 选项 `maxChar`（默认 `0`）。基于 `Sym.simp` 的规范化器现在只对特征未知或不大于 `maxChar` 的类型规范化算术项。因此 `BitVec`、`Fin n`、`UIntN`、`IntN` 上的项默认保持原样，与旧规范化器一致。此前 `BitVec 64` 上的 `x - y` 会变为 `x + 18446744073709551615 * y`，使以 `x - y` 为键的 `[grind =]` 规则以及将 `BitVec`、`UIntN` 项变为 `Nat` 的转换无法识别减法。

- [#15803](https://github.com/leanprover/lean4/pull/15803)
  修复 `grind` 的一处不完备性：若一个 lambda 用作两个不同函数的实参，以前不会对第二个函数进行函数外延性拆分。例如给定 `a = b`，即便 `fun x => k x a` 还出现在假设 `g (fun x => k x a)` 中，现在也能关闭 `f (fun x => k x a) = f (fun x => k x b)`。

- [#15802](https://github.com/leanprover/lean4/pull/15802)
  `grind` 现在从项 `⟨v, h⟩ : {x // p x}` 推出 `p v`，所以即使其中存储的证明 `h` 的类型仅与 `p v` 定义相等，也能使用子类型的事实。例如 `Subtype.forall` 将 `∀ x : {b // R a b}, q x` 规范化为 `∀ b (h : R a b), q ⟨b, h⟩` 后，`⟨b, hab⟩` 在 `hab : diag R a b` 下的实例现在可以消解。

- [#15796](https://github.com/leanprover/lean4/pull/15796)
  `vcgen` 将局部变量 `x` 的纯前置条件 `x = t` 代入目标其余部分，并在局部上下文中保留 `x = t`。例如调用 `let r ← g` 的后置条件为 `r = 41` 时，`f 41` 的规约可用于下一次调用 `f r`。验证条件现在在原先显示 `x` 的地方显示 `t`；这是支持 Iris 的 HeapLang 示例所需的功能。

- [#15773](https://github.com/leanprover/lean4/pull/15773)
  修复 `grind` 使用 `Sym.simp` 规范化器处理 `decide (rc ≤ Int32.minValue + c) = false` 等假设时达到 `maxRecDepth` 的问题，并使规范化器在 `decide` 下重写后生成标准实例。

- [#15772](https://github.com/leanprover/lean4/pull/15772)
  使用 `Sym.simp` 规范化器的 `grind` 现在对满足 `n < 2^32` 的数值计算 `USize.toNat n`，因而能与旧规范化器一样关闭 `0 < (0x10000 : USize).toNat` 等目标。

- [#15770](https://github.com/leanprover/lean4/pull/15770)
  修复 `grind` 使用 `Sym.simp` 规范化器处理 `(let j := k; fun s => s.2 = j) (a, b)` 等假设时失败的问题。`mvcgen` 的框架会产生这种形式。

- [#15767](https://github.com/leanprover/lean4/pull/15767)
  修复 `grind` 使用 `Sym.simp` 规范化器处理 `i : BitVec (id 32)` 上 `i ≠ 0` 等目标时的内核错误。

- [#15766](https://github.com/leanprover/lean4/pull/15766)
  修复 `grind` 使用 `Sym.simp` 规范化器处理特征为零的域上 `a ≠ 1/2` 等假设时的内核错误。

- [#15765](https://github.com/leanprover/lean4/pull/15765)
  修复 `grind` 使用 `Sym.simp` 规范化器处理域上 `z / (-0) = 0` 等目标时的内核错误。

- [#15764](https://github.com/leanprover/lean4/pull/15764)
  当 `Int` 项已经是正规形时，`simp +arith` 会报告没有变化。两个 `grind` 规范化器都会保留数值与原子之间等式的原始方向，包括数值一侧写成 `2 * 3 - 7` 或 `(3 : Fin 5) + 4` 等表达式时。

- [#15763](https://github.com/leanprover/lean4/pull/15763)
  `simp +arith` 和两个 `grind` 规范化器现在分别将 `x + -1 * y = 0` 与 `x + k = 0` 写作 `x = y` 与 `x = -k`。这是文档规定的正规形；此前原本形如 `p = 0` 的输入不会改变，所以 `x + 5 = 0` 和 `x + -1 * y = 0` 保持原状，而 `2 * x = 2 * y` 却会变成 `x = y`。

- [#15760](https://github.com/leanprover/lean4/pull/15760)
  修复 `simp` 在依赖量化 `∀ (h : p), q h`（`p : Prop`）上循环的问题，发生于化简 `p` 返回证明但不改变项时。例如对已经规范化的 `Int` 算术，`simp +arith` 处理含该算术的 `p` 时可能如此。此前 `Subtype.forall` 成为 `grind` 规范化规则后，`grind` 和 `lia` 会在 `∀ (k : ℕ) (x : X k), …` 等假设上达到 `maxRecDepth`。

- [#15753](https://github.com/leanprover/lean4/pull/15753)
  基于 `Sym.simp` 的 `grind` 规范化器（`backward.grind.normalizer := false`）会先对应用的 lambda 实参作 η 归约，再化简函数体，从而可关闭 `id (fun x => Nat.succ x) = id Nat.succ`。lambda 变为 `Nat.succ`，而不是无法与未应用的 `Nat.succ` 联系的 `fun x => x + 1`。旧规范化器通过按定义相等使用 `eq_self` 关闭这类目标；`Sym.simp` 不使用该机制。

- [#15725](https://github.com/leanprover/lean4/pull/15725)
  `grind` 每次规范化模式时不再重新构建 `Sym.simp` 规范化定理集合。使用 `backward.grind.normalizer := false` 时，以前每次应用 `[grind]` 属性以及 `instantiate` 或 `finish` 引用的每个定理都要完整转换 `[grind norm]` 集合，导致 `grind_ite_trace` 超时。

- [#15748](https://github.com/leanprover/lean4/pull/15748)
  将 `Subtype.forall` 和 `Subtype.exists` 加入 `grind` 的规范化规则，使假设 `∀ α : {a // p a}, q α` 变成 `∀ a, p a → q ⟨a, _⟩`。由于 `grind` 会立即拆分子类型绑定，目标中不会包含 `Subtype.val` 项，因此以前无法实例化原来的 E 匹配模式 `Subtype.val ?α`。

- [#15745](https://github.com/leanprover/lean4/pull/15745)
  修复目标类型包裹于 `Expr.mdata` 时 `grind` 不引入蕴涵或全称量词假设的问题，例如使用 `have`（`noImplicitLambda`）后。此前目标会被整体取反，导致规范化器和求解器收到 `¬(p → q)` 形式的假设。

- [#15703](https://github.com/leanprover/lean4/pull/15703)
  修复 `grind` 使用 `Sym.simp` 规范化器（`backward.grind.normalizer false`）时处理 `grind_9216` 等目标的失败。形如 `¬∃ a, (p a ∨ q a) ∧ ∃ b, r a b` 的存在量词否定需要为每个析取项生成一个全称事实，以便各自获得 E 匹配模式。此前 `Sym.simp` 将其保留为体内带析取的单个 `∀ a b, …`。

- [#15701](https://github.com/leanprover/lean4/pull/15701)
  修复在某些半环上使用 `Sym.simp` 规范化器（`backward.grind.normalizer false`）使 `grind` 报告“error while initializing arithmetic operators”的问题。若合成的 `NatCast` 实例与 `Grind.Semiring` 实例的 `natCast` 字段在可约透明度下并非定义相等，即使目标不含转换，以前也可能失败。

````

# 编译器
%%%
file := "Compiler"
tag := "Manual-Releases-v4_37_0-Compiler"
%%%

```markdown

- [#16520](https://github.com/leanprover/lean4/pull/16520)
  修复多处文件描述符泄漏，并使 `io.cpp` 能更可靠地处理 `close` 改写 `errno` 的情况。

- [#14954](https://github.com/leanprover/lean4/pull/14954)
  `Nat.shiftLeft` 对较小的值直接按机器字运算，避免每次移位都调用 GMP，省去三次堆分配，使 `7 <<< 4` 的开销与其他原生 `Nat` 操作相当。

- [#16515](https://github.com/leanprover/lean4/pull/16515)
  修复在 `main` 中抛出 `IO.Error.unexpectedEof` 时的段错误。

- [#16510](https://github.com/leanprover/lean4/pull/16510)
  编译器增加对 2^32 至 2^64 之间 Nat 字面量的专门支持，此前已支持到 2^32。

- [#16357](https://github.com/leanprover/lean4/pull/16357)
  所有平台的 libuv 均升级为 1.53.0。

- [#16376](https://github.com/leanprover/lean4/pull/16376)
  使 `LEAN_STACK_SIZE_KB` 也适用于 libuv 事件循环线程。

- [#16363](https://github.com/leanprover/lean4/pull/16363)
  将各平台的 OpenSSL 更新至最新可用版本。

- [#15586](https://github.com/leanprover/lean4/pull/15586)
  新增 `Runtime.deepCopy` 操作，遍历对象图并复制沿途遇到的所有对象。

- [#16276](https://github.com/leanprover/lean4/pull/16276)
  修复编译代码的内存泄漏：将未提取为闭项的字符串或大型 `Nat` 字面量传给只读该参数的汇合点时会发生，例如使用 `set_option compiler.extract_closed false` 时。

- [#15779](https://github.com/leanprover/lean4/pull/15779)
  使 `IO.appPath` 可用于与父命名空间共享 `/proc` 挂载的 PID 命名空间，例如沙箱和无根容器。

- [#16251](https://github.com/leanprover/lean4/pull/16251)
  违反线性标记时，可以选择打印回溯。

- [#16213](https://github.com/leanprover/lean4/pull/16213)
  检查 olean 压缩器内部的分配失败，缓冲区也改用 Lean 的分配器，不再固定使用 `malloc`。

- [#16195](https://github.com/leanprover/lean4/pull/16195)
  所有 32 位目标的默认线程栈均改为 8 MB，而不限于 Emscripten，修复 #12971 引入的回退。32 位进程没有足够地址空间为每个线程分配 1 GB，创建任务可能以 `failed to create thread: Resource temporarily unavailable` 中止。

- [#16211](https://github.com/leanprover/lean4/pull/16211)
  修复对 USize 作模式匹配的编译。

- [#16137](https://github.com/leanprover/lean4/pull/16137)
  修复 `lean` 在 WebAssembly（wasm32）及 i386 等 32 位目标上的退出码。此前给出 `--version`、`--help`、`--deps` 等选项、未知选项、无效实参、未指定文件或使用 `--run` 时，`lean` 的退出码取自堆地址，而非 0、1 或程序 `main` 的退出码。不带 `--run` 处理文件的运行以 `IO.Process.exit` 结束，因而不受影响。

- [#16090](https://github.com/leanprover/lean4/pull/16090)
  修正八个 FFI 函数的定义，其形参数量与生成的 C 代码传入的数量相差一个。在 WebAssembly 上，若 Lean 的 C++ 与生成的 C 未同时以 LTO 编译，wasm-ld 会为每个函数报告 `function signature mismatch`，调用时会触发陷阱。所有 Lean 程序都会通过 `IO.FS.createTempFile` 和 `IO.FS.createTempDir` 调用其中的 `lean_io_create_tempfile`、`lean_io_create_tempdir`；另六个由 `Lean` 库调用。

- [#16153](https://github.com/leanprover/lean4/pull/16153)
  IR 解释器现在就地执行 `USize`、`UInt64` 和 `Array.uget`/`uset` 原语，不再调用装箱的原生包装器。完整构建 Mathlib 的指令数减少 3.7%。

- [#16148](https://github.com/leanprover/lean4/pull/16148)
  加快 IR 解释器查找被调用函数。Mathlib 总指令数减少 1.8%，单个文件最高减少 8.5%。

- [#16049](https://github.com/leanprover/lean4/pull/16049)
  修复大型列表字面量编译耗时呈二次增长的问题。

- [#16023](https://github.com/leanprover/lean4/pull/16023)
  允许安全地以标量调用 `isExclusiveUnsafe`，并将 `isExclusiveUnsafe` 和 `ptrAddrUnsafe` 标记为 `never_extract`。标量按定义不能共享，因此被视为独占。

- [#15950](https://github.com/leanprover/lean4/pull/15950)
  修复未使用 GMP 的 mpz 实现中的若干问题。

- [#15816](https://github.com/leanprover/lean4/pull/15816)
  根据指针大小而非 `LEAN_EMSCRIPTEN` 选择 `LEAN_SCALAR_PTR_LITERAL` 的形式，修复 wasm32-wasip1、i686 等 32 位目标上静态对象的标量字段，例如名称字面量的哈希。

- [#15890](https://github.com/leanprover/lean4/pull/15890)
  对跨线程共享或从导入环境可达的惰性计算求值时，不再计入强制求值线程的心跳。首先执行求值的线程受调度影响，以前的计数会导致心跳数及 `maxHeartbeats` 错误不确定。线程局部的惰性计算仍按原方式计数。

- [#15774](https://github.com/leanprover/lean4/pull/15774)
  将 LLVM 从 23.1.1 升级到 23.1.3。这也是首次使用基于 RHEL 的新 LLVM 构建，因而兼容更早的 glibc 版本。

```

# FFI
%%%
file := "FFI"
tag := "Manual-Releases-v4_37_0-FFI"
%%%

```markdown

- [#15957](https://github.com/leanprover/lean4/pull/15957)
  删除未使用且不安全的 `lean_utf8_strlen` 函数，修复其处理截断的 UTF-8 输入时可能越过 NUL 结尾缓冲区读取的问题。

- [#15980](https://github.com/leanprover/lean4/pull/15980)
  从 `src` 头文件移除过时的 `lean_string_data` 声明及其 C++ 包装器。此前只删除了函数实现，仍保留了声明。

```

# 服务器
%%%
file := "Server"
tag := "Manual-Releases-v4_37_0-Server"
%%%

```markdown

- [#16314](https://github.com/leanprover/lean4/pull/16314)
  对文档字符串中出现的所有标记记号统一使用 `documentation` 修饰符，取代此前对 Verso 文档字符串内外文本记号的区别处理，方便编辑器兼容更多主题。

- [#15550](https://github.com/leanprover/lean4/pull/15550)
  新增 `#html` 命令，通过部件消息在信息视图中显示 HTML 值。

- [#13674](https://github.com/leanprover/lean4/pull/13674)
  为 Markdown 和 Verso 增加与编辑器 Markdown 主题对应的语义记号。编辑器稍作更新即可让文档字符串获得一致的格式，无需在客户端重新实现这两个复杂解析器。

- [#15846](https://github.com/leanprover/lean4/pull/15846)
  支持折叠作为声明定义体的证明。

```

# Lake
%%%
file := "Lake"
tag := "Manual-Releases-v4_37_0-Lake"
%%%

```markdown

- [#13519](https://github.com/leanprover/lean4/pull/13519)
  将 `Lake.BuildTrace.inputs` 重构为逆序的 `List`。性能剖析显示，即使构建无需执行任何动作，跨线程使用也会使复制 `inputs` 数组耗费大量时间；`List` 避免了这一开销。

- [#16518](https://github.com/leanprover/lean4/pull/16518)
  修复使用 Lake 工件缓存时打开文件导致语言服务器报告“missing data file for module”的错误。这发生在某个依赖私有导入了另一模块，且构建目录中没有适用的 olean 文件（例如之前未经缓存的构建产物）时。

- [#16514](https://github.com/leanprover/lean4/pull/16514)
  将 `LEAN_NUM_THREADS` 传递给 comparator 启动的相关 Lean 子进程。

- [#16351](https://github.com/leanprover/lean4/pull/16351)
  新增包配置选项 `downloadCacheService`。Lake 将该服务作为对该包执行 `lake cache get` 的默认来源。启用工件缓存时，即便没有执行 `lake cache get`，Lake 也会在包构建期间按需下载输出和工件。

- [#16475](https://github.com/leanprover/lean4/pull/16475)
  在运行 `leantar` 前确保移除目标 `ltar` 文件。从缓存恢复的 `ltar` 可能是只读的，会导致 Windows 上的 `leantar` 无法覆盖它。

- [#16471](https://github.com/leanprover/lean4/pull/16471)
  防止并发获取操作覆盖构建存储中的作业，并保证各次获取总是得到同一个作业。

- [#16470](https://github.com/leanprover/lean4/pull/16470)
  修复构建写出新工件后失败、再撤销源文件改动时，新构建输出可能与过期跟踪记录关联的问题。Lake 现在在运行构建动作前先删除跟踪记录。

- [#16472](https://github.com/leanprover/lean4/pull/16472)
  修复若干未将错误正确归入相应构面的作业的问题。

- [#16461](https://github.com/leanprover/lean4/pull/16461)
  自动将下载的工件写入缓存。按需下载现在也像 `lake cache get` 一样先写入临时文件，再以最终名称存储。

- [#16457](https://github.com/leanprover/lean4/pull/16457)
  若模块源文件在构建期间（从计算导入到详译结束）发生变化，就使该模块构建失败，以减少并发编辑导致无效构建的可能性。例如，过去在构建期间编辑源文件，可能会让跟踪记录把编辑前的文件映射到编辑后的构建结果，导致构建存储中的记录出错。

- [#16439](https://github.com/leanprover/lean4/pull/16439)
  修复 Lake 解包 `.ltar` 归档时可能保留过期 `.hash` 文件的问题。过去解包前只删除工件，没有清除其哈希。现在 `clearOutputArtifacts` 和 `clearIROutputArtifacts` 会一并删除工件及其哈希。

- [#16086](https://github.com/leanprover/lean4/pull/16086)
  Lake 的构建存储改用 `Std.Mutex` 管理修改，而不再使用 `IO.Ref`。

- [#16302](https://github.com/leanprover/lean4/pull/16302)
  可以通过新的 `cache_service` TOML 表或 Lean DSL 声明在包中指定缓存服务，并用 `lake cache get --service` 选用。上传（`put` 或 `put-unstaged`）不支持包中指定的服务。每个名称至多对应一个服务；包自身的服务优先于依赖，系统配置中的服务又优先于所有包中的服务。

- [#15861](https://github.com/leanprover/lean4/pull/15861)
  以原子方式写入缓存文件，防止并发读取者观察到只写了一部分的工件。

- [#16121](https://github.com/leanprover/lean4/pull/16121)
  修复 `CacheMap.writeFile` 在锁定文件之前就将其截断的问题。

- [#14725](https://github.com/leanprover/lean4/pull/14725)
  `lake cache get` 和 `lake cache put` 会重试暂时失败的传输，例如连接中断或下载内容损坏。此前一次失败就会使命令失败；现在每次传输最多尝试三次。

- [#15805](https://github.com/leanprover/lean4/pull/15805)
  Lake 优先从构建存储的一份快照计算传递导入闭包，遇到缺失工件时才访问真实构建存储，从而减少对主存储的争用，后者的读取必须是原子的。

- [#16096](https://github.com/leanprover/lean4/pull/16096)
  更明确地说明 comparator 的使用前提和保证。

- [#16083](https://github.com/leanprover/lean4/pull/16083)
  新增 Lake 基准测试，衡量计算模块设置的性能。该计算遍历传递导入图，耗时随导入闭包规模增长。实验表明，在包含数千个模块的项目中，这是重要的可扩展性瓶颈。

- [#15894](https://github.com/leanprover/lean4/pull/15894)
  修复 `lake update --keep-toolchain`，使根包自身 `require` 中锁定的修订优先于其他依赖清单中锁定的修订，与不带该标志时一致。此前根包的条目可能被替换成依赖使用的较旧修订，并标记为继承。

- [#16019](https://github.com/leanprover/lean4/pull/16019)
  `lake comparator` 和 `lake check` 支持 `--json` 标志。指定后，在标准输出上打印一份最终 JSON 报告，取代连续的进度输出。JSON 格式有版本号，便于机器读取；具体格式由 `LakeComparatorReport` 和 `LakeCheckReport` 的 `ToJson`、`FromJson` 实例规定。

- [#15775](https://github.com/leanprover/lean4/pull/15775)
  comparator 要求待填写的定义只写 `sorry`，或写为体部为 `sorry` 的 lambda。这样挑战更规范，也无法事先依赖待填写定义具有某个特定值。

- [#15762](https://github.com/leanprover/lean4/pull/15762)
  `lake check` 现在像 `lake comparator` 一样，先检查项目公理再运行各内核。此前若使用 `--paranoid`，采用了非标准公理（例如经 `native_decide` 引入）的项目只能由外部检查器拒绝，有时得到 `nanoda` panic 等不直观的失败信息，也看不到指出未获准公理的报告。

```

# 其他
%%%
file := "Other"
tag := "Manual-Releases-v4_37_0-Other"
%%%

````markdown

- [#16915](https://github.com/leanprover/lean4/pull/16915)
  更新随附的 Lean Beam，改进诊断处理、推测性命令检查和工具链设置。

- [#16473](https://github.com/leanprover/lean4/pull/16473)
  更新随附的 `lean-beam`，支持推测性性能剖析，并改进 Lean 语言服务器兼容性、取消机制和错误报告。

- [#16349](https://github.com/leanprover/lean4/pull/16349)
  改进 Lean 无法加载 .olean 时的错误消息，例如在 Linux 上达到内存映射上限时。

- [#16107](https://github.com/leanprover/lean4/pull/16107)
  修复内核检查含同一应用的长链的项时出现的二次性能退化，例如 `"ff…f" = String.ofList (List.replicate n 'f')`。

- [#14362](https://github.com/leanprover/lean4/pull/14362)
  使用每模块的前缀树取代导入常量哈希映射。前缀树写入 olean，在首次访问时延迟合并，避免每次导入均从头构建映射。Mathlib 的总构建实际耗时减少 3.0%；导入整个 Mathlib 的 CPU 时间减少 3.4%，内存减少 128 MB；构建期间用于导入的时间减少 36%，代价是 olean 文件增大 1.1%。

- [#15853](https://github.com/leanprover/lean4/pull/15853)
  `Kernel.Environment.replay` 会在添加其他常量前，先添加 `String.ofList` 和 `Char.ofNat`（若存在）。内核将字符串字面量展开为 `String.ofList [Char.ofNat n, …]`，但这两个常量不是归约字符串字面量的声明的语法依赖。如果重放仅按语法依赖排列声明，就可能先检查这类声明而错误地拒绝它，例如：
  ```lean
  theorem t1 : "abc" ++ "def" = "abcdef" := by decide
  ```

````
