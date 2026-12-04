/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

import VersoManual

import Lean.Parser.Command
import Lake.Config.Monad
import Lake.DSL

import Manual.Meta
import Manual.BuildTools.Lake.CLI


open Manual
open Verso.Genre
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

open Lean.Elab.Tactic.GuardMsgs.WhitespaceMode

open Lake.DSL

#doc (Manual) "系统配置" =>
%%%
tag := "lake-system-config"
file := "System-Configuration"
%%%

Lake 的系统配置文件指定适用于所有{tech (key := "workspaces")}[工作区]的配置值。
默认从 `~/.lake/config.toml` 加载，可用环境变量 {envVar}`LAKE_CONFIG` 指定其他路径。
文件不存在时使用默认值。

系统配置文件用于配置 {ref "lake-cache-remote"}[Lake 工件缓存]。
它先于所有包配置加载，其中的设置优先于包声明的设置。


::::tomlTableDocs "cache" "缓存配置" Lake.CacheConfig +table (skip := services)

:::tomlField Lake.CacheConfig defaultService "服务名称" "服务名称" String
未指定 {lakeOpt}`--service` 时，{lake}`cache get` 使用的缓存服务。
必须引用本文件中定义的服务。
若不设置，则默认使用 Reservoir。
:::

:::tomlField Lake.CacheConfig defaultUploadService "服务名称" "服务名称" String
未指定 {lakeOpt}`--service` 时，{lake}`cache put` 使用的缓存服务。
必须引用本文件中定义的服务。
若不设置，运行 {lake}`cache put` 时必须提供 {lakeOpt}`--service` 选项。
:::

:::tomlField Lake.CacheConfig service "缓存服务" "缓存服务" Lake.CacheService
缓存服务的格式与 TOML 格式的{ref "lake-config-cache-services"}[包配置文件]相同。
在系统配置文件中定义的缓存服务可以通过 {lake}`cache put` 上传工件。
:::

::::

:::lakeToml Lake.LakeConfig _root_ -show +error
```toml
cache.defaultService = "elsewhere"
```
```expected
error: the configured default cache service `elsewhere` is not defined; please add a `cache.service` with that name
```
:::

:::lakeToml Lake.LakeConfig _root_ -show +error
```toml
cache.defaultUploadService = "elsewhere"
```
```expected
error: the configured default cache upload service `elsewhere` is not defined; please add a `cache.service` with that name
```
:::

::::example "系统缓存配置"
这个系统配置文件指定了一个名为 `my-service` 的缓存服务。
这个自定义服务被设为 {lake}`cache get` 和 {lake}`cache put` 的默认服务。
要选择 Reservoir 的缓存，请使用 {lakeOpt}`--service reservoir`。
Reservoir 不支持 {lake}`cache put`。

:::lakeToml Lake.LakeConfig _root_
```toml
cache.defaultService = "my-service"
cache.defaultUploadService = "my-service"

[[cache.service]]
name = "my-service"
kind = "s3"
artifactEndpoint = "https://my-service.example.com/a0"
revisionEndpoint = "https://my-service.example.com/r0"
```
```expected
{cache :=
    {defaultService := "my-service",
      defaultUploadService := "my-service",
      services :=
        {'«my-service»' ↦ {name? := some "my-service",
           kind := s3,
           artifactEndpoint := "https://my-service.example.com/a0",
           revisionEndpoint := "https://my-service.example.com/r0"}}}}
```
:::
::::
