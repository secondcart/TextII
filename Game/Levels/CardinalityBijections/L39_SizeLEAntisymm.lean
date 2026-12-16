import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 39
Title "濃度の比較：反対称性に対応する性質"

Introduction "
濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

二方向の単射から得られるのは集合の等号ではなく、濃度の一致です。
"

/-- 濃度の比較：反対称性に対応する性質。 -/
Statement {α β : Type*} (hab : TextII.SizeLE α β) (hba : TextII.SizeLE β α) : TextII.SameSize α β := by
  Hint (strict := true) "{α} から {β} への単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hab} with ⟨f⟩`"
  rcases hab with ⟨f⟩
  Hint (strict := true) "{β} から {α} への単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hba} with ⟨g⟩`"
  rcases hba with ⟨g⟩
  Hint (strict := true) "この性質から全単射を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.schroederBernstein {f} {g} {f}.injective {g}.injective with ⟨h, hh⟩`"
  rcases TextII.schroederBernstein f g f.injective g.injective with ⟨h, hh⟩
  Hint (strict := true) "濃度の一致を示す全単射を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨Equiv.ofBijective {h} {hh}⟩`"
  exact ⟨Equiv.ofBijective h hh⟩

NewTheorem TextII.sizeLETrans

Conclusion "
### 証明を振り返る
双方向に埋め込めれば全単射が存在します。ここで得られる等しさは濃度の一致であり、二つの型は別々のままで構いません。
"
