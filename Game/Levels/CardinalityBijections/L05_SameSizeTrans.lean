import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 5
Title "推移性"

Introduction "
`SameSize α β` は二つの型に全単射が存在することです。全単射のデータと、それが存在するという命題を区別します。

二つの全単射を合成すると全単射です。e.trans d は d を e の後に適用します。
"

/-- 推移性。 -/
Statement {α β γ : Type*} (hab : TextII.SameSize α β) (hbc : TextII.SameSize β γ) : TextII.SameSize α γ := by
  Hint (strict := true) "{α} から {β} への全単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hab} with ⟨e⟩`"
  rcases hab with ⟨e⟩
  Hint (strict := true) "{β} から {γ} への全単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hbc} with ⟨d⟩`"
  rcases hbc with ⟨d⟩
  Hint (strict := true) "目標は `TextII.SameSize {α} {γ}` です。合成した全単射を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{e}.trans {d}⟩`"
  exact ⟨e.trans d⟩

NewTheorem TextII.sameSizeSymm

Conclusion "
### 紙の証明
第一から第二への全単射と、第二から第三への全単射を順に合成する。逆写像は各逆写像を逆順に合成して得られる。したがって第一と第三の集合の間にも全単射がある。
"
