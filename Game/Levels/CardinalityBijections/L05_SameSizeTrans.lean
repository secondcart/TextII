import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 5
Title "推移性"

Introduction "
α と β、β と γ の濃度がそれぞれ一致しています。中間の型 β を通って α の元を γ の元に対応させるには、どちらの写像を先に使いますか。
"

/-- 推移性。 -/
Statement {α β γ : Type*} (hab : TextII.SameSize α β) (hbc : TextII.SameSize β γ) : TextII.SameSize α γ := by
  Hint "{α} から {β} への全単射を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hab} with ⟨e⟩`"
  rcases hab with ⟨e⟩
  Hint "{β} から {γ} への全単射を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hbc} with ⟨d⟩`"
  rcases hbc with ⟨d⟩
  Hint "目標は `TextII.SameSize {α} {γ}` です。合成した全単射を選びます。"
  Hint (hidden := true) "入力例　`exact ⟨{e}.trans {d}⟩`"
  exact ⟨e.trans d⟩

NewTheorem TextII.sameSizeSymm

Conclusion "
### 紙の証明
全単射 e で α から β へ、次に全単射 d で β から γ へ送ります。帰りは d の逆写像、e の逆写像の順です。これで両方向に戻れるので合成も全単射です。Lean ではこの順の合成を `e.trans d` と書きます。
"
