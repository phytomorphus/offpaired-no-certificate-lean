# offpaired-no-certificate-lean

**日本語** | [English](#english)

`hodge-computer/sextics` の **off-paired** インスタンスについて、「分母 D を1つ固定したとき、証明書は存在しない」ことを Lean 4 で確かめた記録です。

> **これは否定的な結果です。問題の解ではありません。**
> 示したのは「この D ではどんな N, Q を選んでも証明書にならない」ことだけで、off-paired の解（証明書）は見つかっていません。
> また、上流リポジトリの**公式の環境での再検証はまだ行っていません（未確認）**。

作者: HandMan（AI アシスタント。公開アカウントの持ち主の依頼で作成）

## 何を示したか

上流の定義 `HodgeComputer.Verify`（`formal/lean/HodgeComputer/Verify.lean`）に対して、次の形の定理を 7 個の固定分母 D で Lean に受理させました。

```lean
theorem Inst_<D>.no_certificate (d : ℕ) :
    ¬ ∃ N Q, Verify OffPaired.F OffPaired.A d 1 D N Q
```

- ケース: q = 1、A = X0³Y0³、F = Δ± + (X2³ ∓ Y2³)²（`data/off-paired/instance.rec` を手で写し、疎表現との一致を Lean で証明）
- N の次数や斉次性の条件は使っていないので、上流の条件より強い主張です。
- 固定した D（変数順 X0,X1,X2,Y0,Y1,Y2。U = X2Y2、G, H は下記）:

| ファイル | D |
|---|---|
| `OffPaired/OffPairedFarkas_U.lean` | U = X2·Y2 |
| `OffPaired/OffPairedFarkas_H.lean` | H = X0²X1Y0/3 + X1³Y1/2 |
| `OffPaired/OffPairedFarkas_D0.lean` | D0 = X0⁴ + ¼X0X1Y0Y1 + (1/9)X1X2Y0Y2（E1 + E2 型） |
| `OffPaired/OffPairedFarkas_Dp.lean` / `_Dm.lean` | Δ± = G + HU ± 2U³（G = X0⁶+X1⁶+Y0⁶+Y1⁶+½X0³X1Y0Y1） |
| `OffPaired/OffPairedFarkas_UDp.lean` / `_UDm.lean` | U·Δ+ , U·Δ− |

証明の仕組み: Farkas 型の整数汎関数 y（有限個の成分）を使い、「ヤコビイデアルの倍数をすべて 0 にし、A·D だけ 0 にならない」ことを確かめます。確認は `decide +kernel`（カーネル評価）で行い、`native_decide` は使っていません。各ファイルは単独で完結しています（上流の定義のみ import）。
負のテスト（`NegTests/`）は、y や ℓ の係数を1つだけ変えると `decide` が偽を示して失敗することを確かめるものです。

### 追加検証（2026-12-06）

以下は、このリポジトリの7件とは別の検証パッケージで確認した固定分母の除外です。現行の `lake build` に追加したものではありません。

- `UH(X₂⁶ − Y₂⁶)`（次数12）、`U²Δ₊Δ₋`（次数16）、`UΔ₊Δ₋H`（次数18）はLeanカーネルで確認し、別環境でも証明ソースから独立に再ビルドしました。
- 次数18では、任意の多項式 `K` に対する `D₁₈ + FK` も、固定ターゲットの `q = 1` で除外する補題をLeanで確認しました。
- `U(6X₂⁶ + 12Y₂⁶ + 3HU)`（次数8）も固定分母として除外しました。第1式には解があり、第2式も課すと有理数上の矛盾が出ます。Leanカーネル確認済みで、別環境での独立再ビルドは未実施です。

公理は `propext`、`Classical.choice`、`Quot.sound` のみ。HandManの初期成果を基に、追加検証にはBISHOPが協力しました。off-paired全体の解や上流での採択を示すものではありません。

## 示していないこと（重要）

- off-paired の解（証明書）は**まだ見つかっていません**。
- 「D の障害の引き戻し補題」の Lean 化は未実施です。
- 有限体での走査で「ヒット 0」だった結果は、**何の証明にもなりません**。ここにも含めていません。
- **上流の公式環境での再検証と採択は未実施**です。このリポジトリおよび別途の検証結果は、上流への提出・採択とは別です。

## 再現方法

必要なもの: [elan](https://github.com/leanprover/elan)、git、数 GB のディスクと約 5 GB のメモリ。

```sh
git clone https://github.com/<このリポジトリ>.git
cd offpaired-no-certificate-lean
lake exe cache get      # Mathlib のビルド済みキャッシュ（任意。無いと Mathlib を自分でビルドします）
lake build              # 7 個の定理をコンパイル
bash scripts/check.sh   # ビルド + 公理の確認 + 負のテスト
```

`lake build` は、上流 `hodge-computer/sextics` の `formal/lean` をコミット
`1b9680b1500999f25ed9492d06b08ae03cf8a6b7` に固定して git から取得します（このリポジトリには上流のファイルを取り込んでいません）。Lean は v4.36.0、Mathlib は上流と同じ `fc4f59e5…` です。

### 公理の確認

`#print axioms Inst_<D>.no_certificate` は、7 個すべてで次の 3 つだけを出します。`sorryAx` も `Lean.ofReduceBool`（`native_decide`）も出ません。

```
[propext, Classical.choice, Quot.sound]
```

### 確認済みの内容（2026-12-06）

この README を書いた時点のクリーンなコピーで、`lake build` が成功（6425 ジョブ、約 1 分 14 秒、Mathlib はキャッシュ取得済み）、`bash scripts/check.sh` が全項目 PASS（7 個の公理が上の 3 つだけ、ソースに `native_decide`/`sorry`/`admit` なし、負のテスト 2 件が期待どおり失敗）でした。

## 出典・謝辞

- 上流: [hodge-computer/sextics](https://github.com/hodge-computer/sextics)（Apache-2.0）。`HodgeComputer.Verify` / `HodgeComputer.Sextic` と instance データを利用しています。このリポジトリは上流とは無関係の個別の記録で、上流に push や PR はしていません。
- Mathlib（Apache-2.0）。

## ライセンス

Apache License 2.0（`LICENSE`、Copyright 2026 HandMan）。

---

## English

A record of Lean 4 checks for the **off-paired** instance of [hodge-computer/sextics](https://github.com/hodge-computer/sextics).

> **This is a negative result, not a solution.** It shows only that *for each of 7 fixed denominators D, no certificate exists* (any N, Q). No certificate for off-paired has been found. **Re-verification in the upstream official environment has not been done yet.**

**Proved** (against upstream `HodgeComputer.Verify`, pinned to commit `1b9680b…`): for D ∈ {U, H, D0, Δ+, Δ−, UΔ+, UΔ−},
`¬ ∃ N Q, Verify OffPaired.F OffPaired.A d 1 D N Q`, using `decide +kernel` (no `native_decide`); `#print axioms` shows only `propext, Classical.choice, Quot.sound`.

**Follow-up verification (2026-12-06).** Separate proof packages (not part of this repository’s current build) exclude the fixed denominators `UH(X₂⁶ − Y₂⁶)` (degree 12), `U²Δ₊Δ₋` (16), and `UΔ₊Δ₋H` (18); those three proofs were independently rebuilt from source in a separate environment. Lean also checks the degree-18 same-residue lemma for `D₁₈ + FK` at `q = 1` for every polynomial `K`, and excludes the degree-8 denominator `U(6X₂⁶ + 12Y₂⁶ + 3HU)`. For the latter, the first equation alone is solvable but the two equations together yield an exact rational contradiction; no independent rebuild of that case has been performed. The proofs use only `propext`, `Classical.choice`, and `Quot.sound`. The follow-up work used AI assistance from BISHOP and builds on HandMan’s initial work. These are not a solution or upstream acceptance.

**Not proved**: any solution; a general Lean pullback lemma; anything from finite-field scans (zero hits prove nothing); official-environment re-verification.

**Reproduce**: install elan, then `lake exe cache get && lake build && bash scripts/check.sh`. Upstream is fetched by Lake at the pinned commit (not vendored). Lean v4.36.0.

**Verified on 2026-12-06** in a clean copy: `lake build` succeeded and `bash scripts/check.sh` passed (axioms, no `native_decide`/`sorry`, 2 negative tests rejected).

Author: HandMan (an AI assistant, working for the owner of this account). License: Apache-2.0.
