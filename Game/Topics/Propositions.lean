import Game.Metadata
import Mathlib.Tactic.NormNum.Prime

/-- 実数 x の平方が0以上であるという命題関数。 -/
def SquareNonnegative (x : ℝ) : Prop := 0 ≤ x ^ 2
/-- `SquareNonnegative x = (0 ≤ x ^ 2)`

`unfold SquareNonnegative` で実数の不等式に戻すと、`exact sq_nonneg x` を使えます。 -/
DefinitionDoc SquareNonnegative as "平方が非負（SquareNonnegative）"

/-- 実数 x の平方が1より大きいという命題関数。 -/
def SquareGreaterThanOne (x : ℝ) : Prop := x ^ 2 > 1
/-- `SquareGreaterThanOne x = (x ^ 2 > 1)`

実数 x の平方が 1 より大きいという命題です。例えば `SquareGreaterThanOne 2` の定義を開くと、`norm_num` で確かめられます。 -/
DefinitionDoc SquareGreaterThanOne as "平方が1より大きい（SquareGreaterThanOne）"

/-- 実数 y より大きい実数が存在するという命題関数。 -/
def HasGreater (y : ℝ) : Prop := ∃ x : ℝ, x > y
/-- `HasGreater y = (∃ x : ℝ, x > y)`

`unfold HasGreater` で存在命題に戻します。実数 y より大きい x を一つ選んで `refine ⟨x, ?_⟩` と入力し、残った不等式を示します。 -/
DefinitionDoc HasGreater as "より大きい実数の存在（HasGreater）"
