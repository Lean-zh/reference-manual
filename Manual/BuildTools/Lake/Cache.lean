/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen, Mac Malone
-/

import VersoManual

import Lean.Parser.Command
import Lake.Build.Package
import Lake.Build.Library
import Lake.Build.Module

import Manual.Meta
import Manual.ZhDocString.BuildTools.Lake

open Manual
open Verso.Genre
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External

set_option guard_msgs.diff true

#doc (Manual) "构建缓存" =>
%%%
file := "Caching-Builds"
tag := "lake-cache"
%%%

大型包的构建可能耗时很久。
在本地开发分支之间切换，还可能导致 Lake 多次重新构建相同的代码，使这个问题更加严重。
为解决这些问题，Lake 提供了多种{deftech (key := "build cache")}_缓存构建_的方法，以便日后复用。
Lake 的{ref "lake-cache-local"}[本地工件缓存]允许在切换分支时，以及同一个包的多个本地副本之间，复用构建产物。
{ref "lake-cache-remote"}[远程工件缓存]将这种复用扩展到不同机器之间，但要求包开发者拥有云存储。
对于没有云存储但已使用 GitHub 的开发者，{ref "lake-github"}[发布版本构建]提供了另一种配置成本较低的方式，可以向用户分发完整的构建产物。

# 工件缓存
%%%
file := "Artifact-Caches"
tag := "lake-cache-local"
%%%

*这是一项仍在开发中的实验性功能。*

Lake 支持{deftech (key := "local cache")}_本地工件缓存_：它保存各个构建产物，并追踪参与生成其最终值的全部输入。
每个 {tech (key := "toolchain")}[工具链] 都有其自己的缓存，因为工具链版本之间的中间构建产物是不兼容的。
不过，一个工具链的缓存在使用它的所有本地 {tech (key := "workspaces")}[工作区] 之间是共享的，因此常见的依赖不需要重新构建。
如果两个具有相同工具链的独立工作区依赖于相同的包，则它们可以共享彼此的构建产物。

因为这是一项实验性功能，所以本地缓存默认处于禁用状态。
只有将环境变量 {envVar}`LAKE_ARTIFACT_CACHE` 设为 `true`，或在{ref "lake-config"}[配置文件]中将字段 {tomlField Lake.PackageConfig}`enableArtifactCache` 设为 `true` 时，才会启用它。


# 远程工件缓存
%%%
file := "Remote-Artifact-Caches"
tag := "lake-cache-remote"
%%%

构建产物可以从远程缓存服务器检索，并放入本地缓存中。
这使得完全避免本地构建成为可能。
{lake}`cache get` 命令用于将工件下载到本地缓存中。

与 {ref "lake-github"}[GitHub 发布版本构建] 相比，远程工件缓存的粒度要细得多。
它追踪源代码文件级别、{tech (key := ".olean files")}[`.olean` 文件] 以及目标代码级别的构建产物，而不是整个包级别的。

## 映射
%%%
file := "Mappings"
tag := "Lean-__________________--_____________________--Lake--____________--__________________--______"
%%%

当传递 `-o` 选项时，{lake}`build` 会追踪用于生成每个构建产物的输入。
它们被存储为 JSON 行格式的 {deftech (key := "mappings file")}_映射文件_，文件中每一行都必须是一个有效的 JSON 对象。
一个映射文件追踪一次构建中的一个包，包含该包在此次构建中涉及的所有中间和最终构建产物。

默认情况下，{lake}`build` 保存工作区{tech (key := "root package")}[根包]的映射。
{lakeOpt}`--package` 选项可选择工作区中的其他包（例如依赖包），改为保存它的映射。
追踪的构建产物包括已经是最新状态、因而没有重新生成的产物，但不包括此次构建未涉及的包目标。
{lake}`cache put` 命令将映射文件中的构建产物从本地缓存上传到远程缓存。

## 缓存服务
%%%
tag := "lake-cache-services"
file := "Cache-Services"
%%%

{deftech (key := "cache service")}_缓存服务_是具有名称的远程服务器，同时提供{tech (key := "artifact")}[构建工件]和{tech (key := "mappings file")}[映射]。
名为 `"reservoir"` 的服务始终可用，提供来自 Reservoir 的缓存数据。
可在 Lake 系统配置文件或{tech (key := "packages")}[包]中定义其他缓存服务。
使用{ref "lake-cli-cache"}[Lake 缓存命令]时，通过 {lakeOpt}`--service` 选项按名称选择缓存服务。

在包中定义缓存服务后，包作者便可向用户提供预构建的工件。
系统配置文件定义的服务既支持用 {lake}`cache get` 读取，也支持用 {lake}`cache put` 写入；包中定义的服务是只读的。

:::paragraph
使用 {lake}`cache services` 查询可用的缓存服务。
如果多个服务同名，传给 {lakeOpt}`--service` 的名称按以下优先级解析：
0. 名称 `"reservoir"` 始终指向 Reservoir。
1. {ref "lake-system-config"}[Lake 系统配置文件]。
2. 根包的 Lake 配置文件。
3. 直接依赖的配置，靠后的 {keywordOf Lake.DSL.requireDecl}`require` 声明优先。
4. 传递依赖的配置，按深度从浅到深查找；同一深度靠后的依赖优先。
:::

:::paragraph
运行 {lake}`cache get` 时指定 {lakeOpt}`--service`，Lake 会获取该服务提供的{tech (key := "mappings file")}[映射文件]和{tech (key := "artifact")}[构建工件]。
使用 {lakeOpt}`--mappings-only` 标志只获取映射文件，并记录可以从该服务下载其中描述的工件。
如果 {lake}`build` 发现所需工件不在本地但某个服务提供该工件，就会在用到时下载。
要使用基于 S3 的服务替代 Reservoir，请为 {lake}`cache get` 指定以下选项：
* 用 {lakeOpt}`--service` 指定服务名称。如果已经设置 {tomlField Lake.CacheConfig (show := "cache.defaultService")}`defaultService`，或用 {lakeOpt}`--package` 选中了配置有下载缓存服务的包，可以省略此选项。
* 用 {lakeOpt}`--scope` 指定缓存的{tech (key := "cache scope")}[作用域]。使用作用域时，服务提供方应告知用户相应的值。
* 可选的 {lakeOpt}`--mappings-only` 将工件下载推迟到构建需要它时。
* 可用 {lakeOpt}`--package` 获取{tech (key := "root package")}[根包]之外的包的映射和工件。
:::


### 服务种类
%%%
tag := "lake-cache-service-kinds"
file := "Service-Kinds"
%%%

远程缓存服务有两种：实现 S3 端点协议的服务，以及实现 Reservoir API 的服务。
两者都保存以内容哈希索引的{tech (key := "artifact")}[构建工件]，也都保存{tech (key := "mappings file")}[映射]。
{lake}`cache put` 命令只支持向 S3 型缓存服务上传。
包或系统配置文件中的 {tomlField Lake.CacheServiceS3Config}`kind` 字段指定服务种类。

S3 型缓存服务需要[兼容 S3](https://docs.aws.amazon.com/AmazonS3/latest/API/Welcome.html) 的存储桶，并带有两个端点。其中一个用于工件，另一个用于与各 Git 修订关联的{tech (key := "mappings file")}[映射]。
两个端点可以指向同一个存储桶。
Lake 按内容哈希从工件端点直接请求文件。
映射则按 Git 修订从修订端点获取。
使用 {lake}`cache put` 向 S3 型缓存服务上传时，Lake 使用 {envVar}`LAKE_CACHE_KEY` 的内容，按 [AWS 签名版本 4 协议](https://docs.aws.amazon.com/AmazonS3/latest/API/sig-v4-authenticating-requests.html)进行身份验证。

S3 端点的目录布局取决于 {tomlField Lake.CacheServiceS3Config}`hasPackageScopes` 字段。
若为默认值 {lean}`true`，则将配置的{tech (key := "cache scope")}[作用域]作为目录前缀。
假设工件端点为 {lit}`ARTS`、作用域为 {lit}`SCOPE`，则哈希值为 {lit}`HASH` 的工件的请求地址是 {lit}`ARTS/SCOPE/HASH.art`。
同样，若修订端点为 {lit}`REVS`，则 {lit}`COMMIT` 的映射的请求地址是 {lit}`REVS/SCOPE/COMMIT.jsonl`。
若指定 {lakeOpt}`--repo` 而非 {lakeOpt}`--scope`，则映射存储目录还会编码平台和工具链。
若 {tomlField Lake.CacheServiceS3Config}`hasPackageScopes` 为 {lean}`false`，则缓存服务只包含单个包的工件和映射，不接受作用域参数。
工件从 {lit}`ARTS/HASH.art` 请求，映射保存在编码平台和工具链的目录中。
这种单包服务可以用作包的下载缓存服务，通过 {tomlField Lake.PackageConfig}`downloadCacheService` 字段设置；多包 S3 服务不支持这一用法。

Reservoir 本身就是一个 Reservoir 型缓存服务。
需要仔细审查可用包或因政策原因无法连接 Reservoir 的组织可以自行实现此类服务。
为此需要实现兼容的 HTTP API。

### 下载缓存服务
%%%
tag := "lake-cache-download-services"
file := "Download-Cache-Services"
%%%

每个包都可以声明一个{deftech (key := "download cache service")}_下载缓存服务_，作为该包构建工件的默认来源。
如果工作区的某个依赖配置了下载缓存服务，Lake 在首次构建该包之前会自动从服务获取{tech (key := "mappings file")}[映射]。
获得映射后，Lake 会按需下载可用的工件。
此外，如果包配置了下载缓存服务，{lake}`cache get` 就将其用作该包的默认缓存。
如果包将 {tomlField Lake.PackageConfig}`preferReleaseBuild` 设为 {lean}`true`，同时配置了下载缓存，则优先使用 GitHub 发布版本构建。

# GitHub 发布版本构建
%%%
file := "GitHub-Release-Builds"
tag := "lake-github"
%%%

Lake 支持将完整的构建工件集合（即打包后的构建目录）上传到包的 GitHub 发布版本，或从中下载。
这使得最终用户能够从云端获取预构建的工件，而无需自己从源码重建整个包。
可以使用 {envVar}`LAKE_NO_CACHE` 环境变量来禁用此功能。

## 下载
%%%
file := "Downloading"
tag := "Lean-__________________--_____________________--Lake--____________--GitHub-__________________--______"
%%%

要下载工件，应配置包选项 `releaseRepo` 和 `buildArchive`，使其指向托管发布版本的 GitHub 仓库以及其中正确的工件名称（如果默认设置不充分）。
然后，设置 `preferReleaseBuild := true`，指示 Lake 将其作为额外的包依赖项获取并解包。

作为标准构建过程的一部分，Lake 仅当需要发布版本构建的包属于依赖时才会获取它（因为根包通常会被修改，所以它往往与此方案不兼容）。
但是，如果希望为根包获取发布版本构建（例如，在克隆发布版本的源代码之后、编辑之前），可以通过 `lake build :release` 手动执行。

Lake 在内部使用 `curl` 下载发布版本，并使用 `tar` 将其解包，因此最终用户必须安装这两种工具才能使用此功能。
如果 Lake 因任何原因未能获取发布版本，它将继续从源代码构建。
该机制在技术上不仅限于 GitHub：任何使用相同 URL 方案的 Git 托管平台同样适用。

## 上传
%%%
file := "Uploading"
tag := "Lean-__________________--_____________________--Lake--____________--GitHub-__________________--______-0"
%%%

要将构建的包作为工件上传到 GitHub 发布版本，Lake 提供了 {lake}`upload` 命令作为便捷的简写。
此命令使用 `tar` 将包的构建目录打包为归档，并使用 `gh release upload` 将其附加到指定标签下预先存在的 GitHub 发布版本中。
因此，为了使用该命令，包的上传者（但不是下载者）需要安装 GitHub 命令行界面 `gh` 并将其包含在 `PATH` 中。
