import GameApi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-- `norm_num` は具体的な数値の計算を証明として確かめます。 -/
TacticDoc norm_num
/-- `intro x` は全称命題の任意の対象を導入します。含意や否定では仮定を受け取ります。 -/
TacticDoc intro
/-- `rcases h with ⟨x, hx⟩` は存在の証明から証人と条件の証明を取り出します。 -/
TacticDoc rcases
/-- `omega` は自然数・整数の線形算術を用いて等式や不等式を示します。 -/
TacticDoc omega
/-- `constructor` は連言や同値を二つのゴールに分けます。先頭から順に解きます。 -/
TacticDoc constructor
/-- `decide` は判定可能なゴールを計算し、真であれば証明します。任意の命題を判定するものではありません。 -/
TacticDoc decide
/-- `have h : P := by ...` は短い補助命題を証明して名前 h を付けます。`have h : P := hp` なら既存の証明 hp を使います。 -/
TacticDoc «have»
/-- `exact hp` は現在のゴールと一致する証明 hp を使います。 -/
TacticDoc exact
/-- `unfold 名前` は定義を展開して、意味を明示します。 -/
TacticDoc unfold
/-- `use t` は存在命題の証人として t を選びます。条件の証明が残る場合は続けて示します。 -/
TacticDoc use
/-- `linarith` は線形な等式・不等式の組合せで結論や矛盾を示します。 -/
TacticDoc linarith
/-- `nlinarith` は多項式を含む等式・不等式に対し、非線形の算術推論も行います。角括弧で追加の証明を渡せます。 -/
TacticDoc nlinarith
/-- `refine ⟨t, ?_⟩` は存在の証人 t を与え、条件の証明をゴールとして残します。`?_` は未完成の証明部分です。 -/
TacticDoc refine

/-- `Nat.prime_two` は自然数2が素数であるという定理です。`exact Nat.prime_two` のように使います。 -/
TheoremDoc Nat.prime_two as "素数の例"
/-- `Iff.rfl` は `P ↔ P` の証明です。左右が定義上同じ命題なら、`exact Iff.rfl` と入力できます。 -/
TheoremDoc Iff.rfl as "同値の反射律（Iff.rfl）"
/-- `sq_nonneg x` は実数 x に対し `0 ≤ x ^ 2` を証明します。 -/
TheoremDoc sq_nonneg as "平方は非負（sq_nonneg）"
/-- `Even n` はある k が存在して n = k + k となる命題です。 -/
DefinitionDoc Even as "偶数（Even）"
/-- `Odd n` は自然数 n についてある k が存在して n = 2 * k + 1 となる命題です。 -/
DefinitionDoc Odd as "奇数（Odd）"
/-- `Nat.Prime n` は自然数 n が素数であるという命題です。 -/
DefinitionDoc Nat.Prime as "素数（Nat.Prime）"

/-- 同じものの等号など、反射律で閉じるゴールを証明します。 -/
TacticDoc rfl

/-- True は常に成り立つ命題です。True.intro はその証明です。 -/
DefinitionDoc True as "真な命題（True）"

/-- False は矛盾を表す命題です。Bool の false とは異なります。 -/
DefinitionDoc False as "偽な命題（False）"

/-- ¬ P は定義上 P → False です。 -/
DefinitionDoc Not as "否定（Not）"
