import Game.Topics.Sets

World "Sets"
Level 1
Title "列挙した集合への所属"

Introduction "
集合は要素の集まりです。Set ℤ は整数を元とする集合の型です。1 が 1, 2, 3 からなる集合に属することを、選言と等号の証明に帰着させます。
"

/-- 列挙した集合への所属。表示された命題を証明してください。 -/
Statement : (1 : ℤ) ∈ ({1, 2, 3} : Set ℤ) := by
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "所属を等号の選言として表します。`change (1 : ℤ) = 1 ∨ 1 = 2 ∨ 1 = 3`。"
  change (1 : ℤ) = 1 ∨ 1 = 2 ∨ 1 = 3
  Hint "1 は最初の要素なので  で左側を選びます。"
  Hint (hidden := true) "1 は最初の要素なので `left` で左側を選びます。"
  left
  Hint "両辺が定義上等しいことを確認する。"
  Hint (hidden := true) "同じものの等号は `rfl` で証明できます。"
  rfl


Conclusion "
集合への所属は命題です。列挙した集合への所属は選言で表現できます。短い別解は `simp` です。
"
