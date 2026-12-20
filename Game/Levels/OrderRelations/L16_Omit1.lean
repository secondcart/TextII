import Game.Topics.OrderRelations

World "OrderRelations"
Level 16
Title "極大元が最大元でない例"

Introduction "
第14問では 3 を除いた集合が極大だと分かりました。もしこれが最大元でもあれば、第15問で比べた二つの集合の間にどんな包含が成り立つでしょうか。
"

/-- 極大元が最大元でない例。 -/
Statement : ¬ TextII.GreatestIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  Hint "第14問の集合が最大元でもあると仮定しましょう。"
  Hint (hidden := true) "入力例　`intro hm`"
  intro hm
  Hint "第15問で否定した包含を導けば矛盾します。その定理を使いましょう。"
  Hint (hidden := true) "入力例　`apply TextII.omitTwoNotSubset`"
  apply TextII.omitTwoNotSubset
  Hint "最大元の第二条件を使えば、包含の左辺が真部分集合であることだけが残ります。"
  Hint (hidden := true) "入力例　`apply {hm}.2`"
  apply hm.2
  Hint "一点を除いた集合が真部分集合になることを示したのは第12問です。"
  Hint (hidden := true) "入力例　`apply TextII.omitProper`"
  apply TextII.omitProper
  Hint "取り除く数の所属を、元を列挙した定義から確認しましょう。"
  Hint (hidden := true) "入力例　`norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]`"
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]

NewTheorem TextII.omitTwoNotSubset

Conclusion "
### 紙の証明
仮に `{1, 2}` が最大元なら、真部分集合 `{1, 3}` もそこに含まれるはずです。第15問よりこの包含は成り立ちません。第14問と合わせると、`{1, 2}` は極大元でありながら最大元ではないと分かります。

### 紙で考える課題

`{1, 2, 3}` の真部分集合をすべて書き、包含関係のハッセ図を描いてください。小さい集合を下に置き、間に別の集合が入らない二つだけを線で結びます。極大元をすべて挙げ、最大元があるかどうかを説明してください。
"
