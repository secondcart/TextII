import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 40
Title "正の有理数への分数写像は全射"

Introduction "正の有理数への分数写像は全射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 正の有理数への分数写像は全射。 -/
Statement : Function.Surjective TextII.posFraction := by
  Hint "任意の正の有理数を取ります。"
  intro r
  Hint "分子の正値性を利用します。"
  have hn := TextII.posRatNumPos r
  Hint "分子を自然数に変換しても正です。"
  have hp : 0 < r.val.num.toNat := by omega
  Hint "分子と分母の組を証人に選びます。"
  refine ⟨(⟨r.val.num.toNat, hp⟩, ⟨r.val.den, r.val.den_pos⟩), ?_⟩
  Hint "正の有理数の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "分数写像の定義を展開します。"
  change (r.val.num.toNat : ℚ) / (r.val.den : ℚ) = r.val
  Hint "自然数から整数に戻しても元の分子です。"
  have hc : (r.val.num.toNat : ℤ) = r.val.num := Int.toNat_of_nonneg (le_of_lt hn)
  Hint "有理数に変換しても値は同じです。"
  have hcq : (r.val.num.toNat : ℚ) = (r.val.num : ℚ) := by exact_mod_cast hc
  Hint "分子を元の整数の値に置き換えます。"
  rw [hcq]
  Hint "分子と分母から元の有理数が得られます。"
  exact Rat.num_div_den r.val

NewDefinition TextII.posFraction
NewTheorem TextII.posRatNumPos

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
