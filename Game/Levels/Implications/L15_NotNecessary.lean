import Game.Topics.Implications

World "Implications"
Level 15
Title "演習3.7(1)②：必要条件ではない"

Introduction "
必要性を確かめるには、矢印を逆にして考えます。n = 2 のとき n² = 4 ですが n は4の倍数ではありません。
"

/-- 演習3.7(1)②：必要条件ではない。表示された命題を証明してください。 -/
Statement : ¬ (∀ n : ℤ, 4 ∣ n ^ 2 → 4 ∣ n) := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で全称命題を仮定します。"
  intro h
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hs : (4 : ℤ) ∣ (2 : ℤ) ^ 2 := ⟨1, rfl⟩` で 4 ∣ 2² を示します。"
  have hs : (4 : ℤ) ∣ (2 : ℤ) ^ 2 := ⟨1, rfl⟩
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have h4 : (4 : ℤ) ∣ 2 := {h} 2 {hs}` とします。"
  have h4 : (4 : ℤ) ∣ 2 := h 2 hs
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "`norm_num at {h4}` で矛盾を示します。"
  norm_num at h4

Conclusion "
4の倍数であることは平方が4の倍数となるための十分条件ですが、必要条件ではありません。具体的な反例で必要性を否定しました。
"
