import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 38
Title "濃度の比較：推移性"

Introduction "
濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

二つの単射を合成することで、濃度の大小の推移性を示します。
"

/-- 濃度の比較：推移性。 -/
Statement {α β γ : Type*} (hab : TextII.SizeLE α β) (hbc : TextII.SizeLE β γ) : TextII.SizeLE α γ := by
  Hint (strict := true) "{α} から {β} への単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hab} with ⟨f⟩`"
  rcases hab with ⟨f⟩
  Hint (strict := true) "{β} から {γ} への単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hbc} with ⟨g⟩`"
  rcases hbc with ⟨g⟩
  Hint (strict := true) "合成写像を証人として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.sizeLEOfInj ({g} ∘ {f})`"
  apply TextII.sizeLEOfInj (g ∘ f)
  Hint (strict := true) "第16回で証明した単射同士の合成を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.compInjective {f} {g} {f}.injective {g}.injective`"
  exact TextII.compInjective f g f.injective g.injective

NewTheorem TextII.sizeLERefl

Conclusion "
### 証明を振り返る
二つの埋め込みを順に使っても異なる入力は区別されます。その合成が最初の型から最後の型への埋め込みになります。
"
