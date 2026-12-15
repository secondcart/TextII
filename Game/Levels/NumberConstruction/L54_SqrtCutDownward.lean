import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 54
Title "演習26.3(6)：平方根の切断は下に閉じている"

Introduction "演習26.3(6)：平方根の切断は下に閉じている。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(6)：平方根の切断は下に閉じている。 -/
Statement : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut := by
  Hint "任意の二つの元を取ります。"
  intro x hx y hy
  Hint "仮定を展開します。"
  change x ≤ 0 ∨ x ^ 2 < 2 at hx
  Hint "目標を展開します。"
  change y ≤ 0 ∨ y ^ 2 < 2
  Hint "y が非正かどうかで場合分けします。"
  by_cases h : y ≤ 0
  Hint "非正なら左側の条件です。"
  exact Or.inl h
  Hint "正の場合には平方を比較します。"
  right
  Hint "x は正です。"
  have hx0 : 0 < x := by linarith
  Hint "x の平方は2未満です。"
  have hs := hx.resolve_left (not_le_of_gt hx0)
  Hint "正の数の平方の比較から結論します。"
  nlinarith [mul_pos (show 0 < x - y by linarith) (show 0 < x + y by linarith)]

NewTheorem TextII.sqrtCutProper

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
