import Game.Topics.Quantifiers

World "Quantifiers"
Level 7
Title "制限付き存在量化：正で平方が4"

Introduction "
今度は候補が集合に属することも証明する必要があります。-2も平方は4ですが正ではありません。
"

/-- 制限付き存在量化：正で平方が4。表示された命題を証明してください。 -/
Statement : ∃ x ∈ ({x : ℝ | 0 < x}), x ^ 2 = 4 := by
  Hint "正の解2を選び、所属条件と平方の条件を残します。。"
  Hint (hidden := true) "正の解2を選び、所属条件と平方の条件を残します。`refine ⟨2, ?_, ?_⟩`。"
  refine ⟨2, ?_, ?_⟩
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "所属条件を `change 0 < (2 : ℝ)` で不等式にします。"
  change 0 < (2 : ℝ)
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "2が正であることを `norm_num` で証明します。"
  norm_num
  Hint "次のゴールは平方が4であることです。。"
  Hint (hidden := true) "次のゴールは平方が4であることです。`norm_num`。"
  norm_num

Conclusion "
制限付き存在量化は所属と性質の両方が必要なので、含意でなく連言になります。
"
