import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 20
Title "法4の合同なら法2の合同"

Introduction "
法 4 の同じ類から二つの代表元を取ります。この二つは法 2 でも同じ類に入るでしょうか。第11回の `TextII.modRel` は、差が法の整数倍であることを表します。
"

/-- 法4の合同なら法2の合同。 -/
Statement (a b : ℤ) (h : TextII.modRel 4 a b) : TextII.modRel 2 a b := by
  Hint "法4の合同の証人を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint "今度は同じ差を、法 2 での合同の定義に合わせて表します。"
  Hint (hidden := true) "入力例　`unfold TextII.modRel`"
  unfold TextII.modRel
  Hint "差は 4 に {k} を掛けたものです。これは 2 の何倍でしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨2 * {k}, ?_⟩`"
  refine ⟨2 * k, ?_⟩
  Hint "差を {hk} で書き換えます。"
  Hint (hidden := true) "入力例　`rw [{hk}]`"
  rw [hk]
  Hint "積の等式を証明します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

Conclusion "
### 紙の証明
a−b が 4k なら a−b = 2(2k) と書けます。2k は整数なので、法 4 で合同な代表元は必ず法 2 でも合同になります。
"
