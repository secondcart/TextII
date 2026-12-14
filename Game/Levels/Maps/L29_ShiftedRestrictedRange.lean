import Game.Topics.Maps

World "Maps"
Level 29
Title "演習13.5-B：制限した写像の像"

Introduction "定義域を非負実数に制限しても終域は実数です。内側の山括弧は部分型、外側は存在命題の証明を作ります。"

/-- 演習13.5-B：制限した写像の像。表示された命題を証明してください。 -/
Statement : Set.range TextII.shiftedRestricted = Set.Ici (-1 : ℝ) := by
  Hint "集合の外延性を使います。"
  apply Set.ext
  Hint "任意の出力 y を取ります。"
  intro y
  Hint "所属を存在命題に展開します。"
  change (∃ x : TextII.NonnegReal, x.val ^ 2 - 1 = y) ↔ -1 ≤ y
  Hint "両方向を証明します。"
  constructor
  Hint "像に属すると仮定します。"
  intro hy
  Hint "部分型の入力 x を取り出します。"
  rcases hy with ⟨x, hx⟩
  Hint "平方の非負性を用意します。"
  have hn : 0 ≤ x.val ^ 2 := sq_nonneg x.val
  Hint "等式と非負性を組み合わせます。"
  linarith
  Hint "逆方向の仮定を取ります。"
  intro hy
  Hint "`have hnonneg : 0 ≤ y + 1 := by linarith` で、逆方向の仮定から平方根の中身の非負性を得ます。"
  have hnonneg : 0 ≤ y + 1 := by linarith
  Hint "非負性を持つ部分型の値を証人にします。"
  refine ⟨⟨Real.sqrt (y + 1), Real.sqrt_nonneg _⟩, ?_⟩
  Hint "部分型の値を展開します。"
  change (Real.sqrt (y + 1)) ^ 2 - 1 = y
  Hint "平方根の二乗を書き換えます。"
  rw [Real.sq_sqrt hnonneg]
  Hint "残りの等式を示します。"
  ring

NewTheorem Real.sqrt_nonneg TextII.shiftedRange
NewDefinition TextII.shiftedRestricted

Conclusion "制限前と同じ像です。"
