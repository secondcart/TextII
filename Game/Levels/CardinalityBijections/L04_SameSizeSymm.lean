import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 4
Title "対称性"

Introduction "
`SameSize α β` は二つの型に全単射が存在することです。全単射のデータと、それが存在するという命題を区別します。

全単射の逆写像も全単射です。
"

/-- 対称性。 -/
Statement {α β : Type*} (h : TextII.SameSize α β) : TextII.SameSize β α := by
  Hint (strict := true) "全単射 e を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "逆向きの全単射を証人として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{e}.symm⟩`"
  exact ⟨e.symm⟩

NewTheorem TextII.sameSizeRefl

Conclusion "
### 紙の証明
二つの集合が同じ濃度なら、第一の集合から第二の集合への全単射が存在する。その逆写像は第二の集合から第一の集合への全単射なので、両者の順を入れ替えても等濃である。
"
