import Game.Topics.OrderRelations

World "OrderRelations"
Level 41
Title "整除順序で最大元が存在しない例"

Introduction "
第39問の上限と第40問の非所属を結び付けて、最大元が存在しないことを示します。第21問で最大元を上限とみなした後、どの一意性を使えばよいでしょうか。
"

/-- 整除順序で最大元が存在しない例。 -/
Statement : ¬ ∃ m, TextII.GreatestIn TextII.dvdOrder TextII.B46 m := by
  Hint "最大元が存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "最大元とその証明を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨m, hm⟩`"
  rcases h with ⟨m, hm⟩
  Hint (strict := true) "第21問で {m} の最大性を上限の条件に言い換えると、第39問の結果と比較できます。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : TextII.SupIn TextII.dvdOrder TextII.B46 {m} := TextII.greatestSup {hm}`"
  have hs : TextII.SupIn TextII.dvdOrder TextII.B46 m := TextII.greatestSup hm
  Hint (strict := true) "半順序で上限は一意なので {m} は12です。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {m} = TextII.p12 := TextII.supUnique TextII.dvdPartial {hs} TextII.sup46`"
  have heq : m = TextII.p12 := TextII.supUnique TextII.dvdPartial hs TextII.sup46
  Hint "最大元を12に置き換えます。"
  Hint (hidden := true) "入力例　`subst {m}`"
  subst m
  Hint "最大元の所属と12の非所属が矛盾します。"
  Hint (hidden := true) "入力例　`exact TextII.p12NotMem {hm}.1`"
  exact TextII.p12NotMem hm.1

NewTheorem TextII.p12NotMem

Conclusion "
### 紙の証明
最大元があれば、それは上限でもあります。上限は一意であり既に 12 だと求めました。しかし 12 は集合の元ではありません。最大元の所属条件に矛盾するので最大元は存在しません。

### 紙で考える課題

正の自然数を整除で順序付けます。`{4, 6}` の極大元は何個ありますか。二つの向きの整除を調べ、最大元が存在しないことと矛盾しない理由を説明してください。
"
