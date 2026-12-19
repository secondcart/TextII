import Game.Doc.Sets

namespace TextII

/-- 平方が4未満の実数全体。 -/
def squareBelowFour : Set ℝ := {x : ℝ | x ^ 2 < 4}

/-- 数・一点集合・空集合の簡易的な符号。一般の集合論の実装ではない。 -/
inductive Obj where
  | num (n : ℤ)
  | single (x : Obj)
  | empty
  deriving DecidableEq

-- 一点集合を包む順序が見えるように、ゴールでも前置の形で表示する。
attribute [pp_nodot] TextII.Obj.single

/-- 数1と一点集合の符号からなる集合。 -/
def mixedC : Set Obj := {Obj.num 1, Obj.single (Obj.num 1)}

/-- 数1と数2の符号からなる集合。 -/
def mixedA : Set Obj := {Obj.num 1, Obj.num 2}

/-- 等号と双方向の包含。 -/
theorem eqIffSubsetBoth {α : Type*} (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A := by
  constructor
  intro h
  subst B
  constructor
  intro x hx
  exact hx
  intro x hx
  exact hx
  intro h
  rcases h with ⟨hAB, hBA⟩
  ext x
  constructor
  intro hx
  exact hAB hx
  intro hx
  exact hBA hx

/-- 空集合は任意の集合の部分集合。 -/
theorem emptySubset {α : Type*} (A : Set α) : (∅ : Set α) ⊆ A := by
  intro x hx
  change False at hx
  exact False.elim hx

end TextII

/--
`TextII.squareBelowFour = {x : ℝ | x ^ 2 < 4}`

平方が4未満の実数全体です。`x ∈ TextII.squareBelowFour` は `x ^ 2 < 4` と同じ条件なので、`change x ^ 2 < 4` で所属を不等式に直せます。
-/
DefinitionDoc TextII.squareBelowFour as "squareBelowFour"
/--
数・一点集合・空集合の符号をまとめた帰納型です。次の3種類のコンストラクタがあります。

- `TextII.Obj.num (n : ℤ)` は整数の符号です。
- `TextII.Obj.single (x : TextII.Obj)` は一点集合の符号です。
- `TextII.Obj.empty` は空集合の符号です。

このゲームでは包む順序が分かるように、`TextII.Obj.single x` を前置の形で表示します。通常の Lean では `x.single` と表示されることもあります。`(TextII.Obj.num 1).single.single` は `TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1))` と同じ符号で、数 1 の符号を内側から二重に包んだものです。

異なるコンストラクタから作った符号は等しくなく、`single` 同士の等号からは中身の等号が従います。例えば `h : TextII.Obj.num 1 = TextII.Obj.empty` のような仮定は `cases h` で矛盾として処理できます。この型は数と集合を区別する練習用です。任意の集合を表現する型ではありません。
-/
DefinitionDoc TextII.Obj as "Obj"
/--
`TextII.mixedC = {TextII.Obj.num 1, TextII.Obj.single (TextII.Obj.num 1)}`

数 1 と一点集合 {1} の符号を元とする `Set TextII.Obj` 型の集合です。`unfold TextII.mixedC` で定義を開き、`rw [Set.mem_insert_iff, Set.mem_singleton_iff]` で所属を二つの等号の選言に直せます。
-/
DefinitionDoc TextII.mixedC as "mixedC"
/--
`TextII.mixedA = {TextII.Obj.num 1, TextII.Obj.num 2}`

数 1 と数 2 の符号を元とする `Set TextII.Obj` 型の集合です。`unfold TextII.mixedA` で定義を開き、`rw [Set.mem_insert_iff, Set.mem_singleton_iff]` で所属を二つの等号の選言に直せます。
-/
DefinitionDoc TextII.mixedA as "mixedA"
/--
`TextII.eqIffSubsetBoth A B : A = B ↔ A ⊆ B ∧ B ⊆ A`

所属条件の同値と双方向の包含を結び付ける定理です。`h : A = B` から `(TextII.eqIffSubsetBoth A B).mp h` で包含を取り出し、両方向の包含が連言として `h` にあれば `exact (TextII.eqIffSubsetBoth A B).mpr h` で等号を示せます。
-/
TheoremDoc TextII.eqIffSubsetBoth as "eqIffSubsetBoth"
/--
`TextII.emptySubset A : ∅ ⊆ A`

空集合には元がないので、どの集合にも含まれます。例えば `exact TextII.emptySubset TextII.mixedA` によって具体的な集合についての包含を示せます。
-/
TheoremDoc TextII.emptySubset as "emptySubset"
