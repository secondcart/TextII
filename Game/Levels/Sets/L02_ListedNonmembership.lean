import Game.Topics.Sets

World "Sets"
Level 2
Title "列挙した集合への非所属"

Introduction "
4 はどの要素とも等しくありません。非所属は所属の否定です。選言の三つの場合をそれぞれ否定します。
"

/-- 列挙した集合への非所属。表示された命題を証明してください。 -/
Statement : (4 : ℤ) ∉ ({1, 2, 3} : Set ℤ) := by
  Hint "`change ¬ ((4 : ℤ) = 1 ∨ 4 = 2 ∨ 4 = 3)` で所属条件を展開します。"
  change ¬ ((4 : ℤ) = 1 ∨ 4 = 2 ∨ 4 = 3)
  Hint "`intro h` で所属すると仮定します。"
  intro h
  Hint "`rcases {h} with h1 | h2 | h3` で三つの場合に分けます。"
  rcases h with h1 | h2 | h3
  Hint "4 = 1 は矛盾です。`norm_num at {h1}`。"
  norm_num at h1
  Hint "4 = 2 も矛盾です。`norm_num at {h2}`。"
  norm_num at h2
  Hint "4 = 3 も矛盾です。`norm_num at {h3}`。"
  norm_num at h3

Conclusion "
非所属を示すには、所属を仮定して False を導けばよいのです。
"
