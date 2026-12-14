import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 55
Title "任意演習19.9-D：共通列挙規則の全射性"

Introduction "任意演習19.9-D：共通列挙規則の全射性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 任意演習19.9-D：共通列挙規則の全射性。 -/
Statement : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2) := by
  Hint "任意の有理数を取ります。"
  intro r
  Hint "分母と分子の番号を選びます。"
  refine ⟨(⟨r.den, r.den_pos⟩, TextII.intEquiv r.num), ?_⟩
  Hint "共通列挙規則を展開します。"
  change (TextII.intEquiv.symm (TextII.intEquiv r.num) : ℚ) / (r.den : ℚ) = r
  Hint "整数の番号付けの逆写像によって分子を復元します。"
  rw [TextII.intEquiv.symm_apply_apply]
  Hint "元の有理数になります。"
  exact Rat.num_div_den r

NewDefinition TextII.commonEnumeration
NewTheorem TextII.exercise19_9

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
