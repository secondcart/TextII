import Game.Topics.Sets

World "Sets"
Level 2
Title "列挙した集合への非所属"

Introduction "
4 はどの要素とも等しくありません。非所属は所属の否定です。選言の三つの場合をそれぞれ否定します。
"

/-- 列挙した集合への非所属。 -/
Statement : (4 : ℤ) ∉ ({1, 2, 3} : Set ℤ) := by
  Hint (strict := true) "4 が集合に入らないことを、三つの等号のいずれも成立しないという条件に直します。"
  Hint (hidden := true) (strict := true) "入力例　`change ¬ ((4 : ℤ) = 1 ∨ 4 = 2 ∨ 4 = 3)`"
  change ¬ ((4 : ℤ) = 1 ∨ 4 = 2 ∨ 4 = 3)
  Hint (strict := true) "三つの候補のどれかと 4 が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "相手が 1、2、3 のどれかで矛盾のもとになる等式が変わります。三つに分けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with h1 | h2 | h3`"
  rcases h with h1 | h2 | h3
  Hint (strict := true) "最初の枝では 4 と 1 が等しいという仮定を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h1}`"
  norm_num at h1
  Hint (strict := true) "次の枝では 4 と 2 を比べます。この等式も成り立ちません。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h2}`"
  norm_num at h2
  Hint (strict := true) "最後の候補は 3 です。4 = 3 という仮定を調べましょう。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h3}`"
  norm_num at h3

Conclusion "
### 証明を振り返る
4 は 1、2、3 のいずれとも異なります。所属を示すときには一つの一致で十分でしたが、非所属を示すにはすべての候補を排除します。
"
