import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 41
Title "例26.1：1に近づく列はCauchy列"

Introduction "例26.1：1に近づく列はCauchy列。定義と既習の定理を一つずつ使いましょう。"

/-- 例26.1：1に近づく列はCauchy列。 -/
Statement : TextII.RatCauchy TextII.nearOne := by
  Hint "任意の正の誤差を取ります。"
  intro ε hε
  Hint "誤差を半分にして逆数の評価を得ます。"
  rcases TextII.recipSmall (ε / 2) (by linarith) with ⟨N, hN⟩
  Hint "その添字を使います。"
  refine ⟨N, ?_⟩
  Hint "二つの十分先の添字を取ります。"
  intro m n hm hn
  Hint "第一の逆数の評価です。"
  have ha := hN m hm
  Hint "第二の逆数の評価です。"
  have hb := hN n hn
  Hint "定数1が打ち消し合います。"
  have he : TextII.nearOne m - TextII.nearOne n = TextII.recip m - TextII.recip n := by unfold TextII.nearOne; ring
  Hint "差を書き換えます。"
  rw [he]
  Hint "0を経由する三角不等式です。"
  have ht := abs_sub_le (TextII.recip m) 0 (TextII.recip n)
  Hint "0との差と絶対値の符号を整理します。"
  rw [sub_zero, zero_sub, abs_neg] at ht
  Hint "二つの評価を組み合わせます。"
  linarith

NewDefinition TextII.nearOne
NewTheorem TextII.recipSmall

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
