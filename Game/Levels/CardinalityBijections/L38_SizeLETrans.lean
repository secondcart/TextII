import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 38
Title "濃度の比較：推移性"

Introduction "
第5問では全単射をつなぎました。今回は α から β、β から γ への単射だけが与えられます。合成で入力を区別できるでしょうか。
"

/-- 濃度の比較：推移性。 -/
Statement {α β γ : Type*} (hab : TextII.SizeLE α β) (hbc : TextII.SizeLE β γ) : TextII.SizeLE α γ := by
  Hint "{α} から {β} への単射を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hab} with ⟨f⟩`"
  rcases hab with ⟨f⟩
  Hint "{β} から {γ} への単射を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hbc} with ⟨g⟩`"
  rcases hbc with ⟨g⟩
  Hint "合成写像を証人として選びます。"
  Hint (hidden := true) "入力例　`apply TextII.sizeLEOfInj ({g} ∘ {f})`"
  apply TextII.sizeLEOfInj (g ∘ f)
  Hint "第16回で証明した単射同士の合成を使います。"
  Hint (hidden := true) "入力例　`exact TextII.compInjective {f} {g} {f}.injective {g}.injective`"
  exact TextII.compInjective f g f.injective g.injective

NewTheorem TextII.sizeLERefl

Conclusion "
### 証明を振り返る
合成した出力が一致したら、後の写像の単射性で中間の値が一致し、最初の写像の単射性で入力が一致します。したがって α の濃度は γ の濃度以下です。
"
