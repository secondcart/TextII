import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 4
Title "対称性"

Introduction "
第3問では出発点と行き先が同じでした。異なる二つの型を結ぶ対応では、向きを逆にするために何を使えますか。
"

/-- 対称性。 -/
Statement {α β : Type*} (h : TextII.SameSize α β) : TextII.SameSize β α := by
  Hint "全単射 e を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint "取り出した対応をどちら向きに使いますか。"
  Hint (hidden := true) "入力例　`exact ⟨{e}.symm⟩`"
  exact ⟨e.symm⟩

NewTheorem TextII.sameSizeRefl

Conclusion "
### 紙の証明
α から β への全単射があれば、その逆写像は β から α への全単射です。したがって濃度の一致は対称的です。
"
