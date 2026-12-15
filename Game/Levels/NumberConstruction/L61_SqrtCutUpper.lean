import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 61
Title "有理数の切断：上界の条件"

Introduction "有理数の切断：上界の条件。定義と既習の定理を一つずつ使いましょう。"

/-- 有理数の切断：上界の条件。 -/
Statement (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : ∀ x ∈ TextII.sqrtCut, x ≤ s := by
  Hint "任意の切断の元を取ります。"
  intro x hx
  Hint "所属条件を展開します。"
  change x ≤ 0 ∨ x ^ 2 < 2 at hx
  Hint "二つの場合を分けます。"
  rcases hx with h | h
  Hint "非正なら直ちに上界以下です。"
  linarith
  Hint "平方が2未満の場合、上界を超えると仮定します。"
  by_contra hn
  Hint "上界を超えるので正です。"
  have hlt : s < x := lt_of_not_ge hn
  Hint "平方を比較すると矛盾です。"
  nlinarith [mul_pos (show 0 < x - s by linarith) (show 0 < x + s by linarith)]

NewTheorem TextII.sqrtCutIsCut

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
