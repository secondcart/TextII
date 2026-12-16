import Game.Topics.Sets

World "Sets"
Level 2
Title "列挙した集合への非所属"

Introduction "
4 はどの要素とも等しくありません。非所属は所属の否定です。選言の三つの場合をそれぞれ否定します。
"

/-- 列挙した集合への非所属。表示された命題を証明してください。 -/
Statement : (4 : ℤ) ∉ ({1, 2, 3} : Set ℤ) := by
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change ¬ ((4 : ℤ) = 1 ∨ 4 = 2 ∨ 4 = 3)` で所属条件を展開します。"
  change ¬ ((4 : ℤ) = 1 ∨ 4 = 2 ∨ 4 = 3)
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で所属すると仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with h1 | h2 | h3` で三つの場合に分けます。"
  rcases h with h1 | h2 | h3
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "4 = 1 は矛盾です。`norm_num at {h1}`。"
  norm_num at h1
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "4 = 2 も矛盾です。`norm_num at {h2}`。"
  norm_num at h2
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "4 = 3 も矛盾です。`norm_num at {h3}`。"
  norm_num at h3

Conclusion "
非所属を示すには、所属を仮定して False を導けばよいのです。
"
