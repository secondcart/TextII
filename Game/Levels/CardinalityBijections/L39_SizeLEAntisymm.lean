import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 39
Title "二方向の単射から濃度の一致へ"

Introduction "
第37・38問に続いて、大小が両向きに成り立つ場合を調べます。第36問の二つの区間を思い出すと、同じだと言えるのは何でしょうか。
"

/-- 二方向の単射から濃度の一致へ。 -/
Statement {α β : Type*} (hab : TextII.SizeLE α β) (hba : TextII.SizeLE β α) : TextII.SameSize α β := by
  Hint "{α} から {β} への単射を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hab} with ⟨f⟩`"
  rcases hab with ⟨f⟩
  Hint "{β} から {α} への単射を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hba} with ⟨g⟩`"
  rcases hba with ⟨g⟩
  Hint (strict := true) "二方向の単射に第26問の Schröder–Bernstein の定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.schroederBernstein {f} {g} {f}.injective {g}.injective with ⟨h, hh⟩`"
  rcases TextII.schroederBernstein f g f.injective g.injective with ⟨h, hh⟩
  Hint "濃度の一致を示す全単射を作ります。"
  Hint (hidden := true) "入力例　`exact ⟨Equiv.ofBijective {h} {hh}⟩`"
  exact ⟨Equiv.ofBijective h hh⟩

NewTheorem TextII.sizeLETrans

Conclusion "
### 証明を振り返る
各向きの埋め込みを取り出し、第26問の Schröder–Bernstein の定理を使うと全単射が存在します。`Equiv.ofBijective` で古典的選択を使って逆写像も与えます。得られたのは濃度の一致で、二つの型が同一だという結論までは出ません。
"
