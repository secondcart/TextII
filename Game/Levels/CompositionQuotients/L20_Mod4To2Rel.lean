import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 20
Title "法4の合同なら法2の合同"

Introduction "
法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

差が 4k なら 2(2k) と書けます。
"

/-- 法4の合同なら法2の合同。 -/
Statement (a b : ℤ) (h : TextII.modRel 4 a b) : TextII.modRel 2 a b := by
  Hint (strict := true) "法4の合同の証人を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint (strict := true) "法2の合同を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.modRel`"
  unfold TextII.modRel
  Hint (strict := true) "証人 2 * {k} を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨2 * {k}, ?_⟩`"
  refine ⟨2 * k, ?_⟩
  Hint (strict := true) "差を {hk} で書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hk}]`"
  rw [hk]
  Hint (strict := true) "積の等式を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

Conclusion "
### 紙の証明
a−b が 4k なら a−b = 2(2k) と書けます。2k は整数なので、法 4 で合同な代表元は必ず法 2 でも合同になります。
"
