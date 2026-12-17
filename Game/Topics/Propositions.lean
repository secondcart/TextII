import Game.Metadata
import Mathlib.Tactic.NormNum.Prime

/-- 実数 x の平方が0以上であるという命題関数。 -/
def SquareNonnegative (x : ℝ) : Prop := 0 ≤ x ^ 2
/-- `SquareNonnegative x` は x の平方が0以上という命題です。 -/
DefinitionDoc SquareNonnegative as "平方が非負（SquareNonnegative）"

/-- 実数 x の平方が1より大きいという命題関数。 -/
def SquareGreaterThanOne (x : ℝ) : Prop := x ^ 2 > 1
/-- `SquareGreaterThanOne x` は x の平方が1より大きいという命題です。 -/
DefinitionDoc SquareGreaterThanOne as "平方が1より大きい（SquareGreaterThanOne）"

/-- 実数 y より大きい実数が存在するという命題関数。 -/
def HasGreater (y : ℝ) : Prop := ∃ x : ℝ, x > y
/-- `HasGreater y` は `∃ x : ℝ, x > y` を表します。 -/
DefinitionDoc HasGreater as "より大きい実数の存在（HasGreater）"
