import Game.Topics.OrderRelations

World "OrderRelations"
Level 41
Title "最大元は存在しない"

Introduction "
順序を「割り切る」と定めると上界は公倍数です。最小上界を調べるには、すべての公倍数を割り切るかを確認します。

個別の計算ではなく一般定理を再利用します。最大元、上限、半順序のつながりを確認しましょう。
"

/-- 最大元は存在しない。 -/
Statement : ¬ ∃ m, TextII.GreatestIn TextII.dvdOrder TextII.B46 m := by
  Hint (strict := true) "最大元が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "最大元とその証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨m, hm⟩`"
  rcases h with ⟨m, hm⟩
  Hint (strict := true) "最大元なら上限です。途中で使う `TextII.SupIn TextII.dvdOrder TextII.B46 {m}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : TextII.SupIn TextII.dvdOrder TextII.B46 {m} := TextII.greatestSup {hm}`"
  have hs : TextII.SupIn TextII.dvdOrder TextII.B46 m := TextII.greatestSup hm
  Hint (strict := true) "半順序で上限は一意なので {m} は12です。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {m} = TextII.p12 := TextII.supUnique TextII.dvdPartial {hs} TextII.sup46`"
  have heq : m = TextII.p12 := TextII.supUnique TextII.dvdPartial hs TextII.sup46
  Hint (strict := true) "最大元を12に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {m}`"
  subst m
  Hint (strict := true) "最大元の所属と12の非所属が矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.p12NotMem {hm}.1`"
  exact TextII.p12NotMem hm.1

NewTheorem TextII.p12NotMem

Conclusion "
### 紙の証明
最大元があれば、それは上限でもあります。上限は一意であり既に 12 だと求めました。しかし 12 は集合の元ではありません。最大元の所属条件に矛盾するので最大元は存在しません。
"
