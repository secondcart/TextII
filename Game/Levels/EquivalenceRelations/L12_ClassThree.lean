import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 12
Title "合同な整数の同値類は等しい"

Introduction "
3 の倍数全体を、代表元 3 で書いても 0 で書いても同じ集合になることを示します。すべての元を調べずに済む条件を前問で得ました。
"

/-- 合同な整数の同値類は等しい。 -/
Statement : TextII.eqClass (TextII.modRel 3) 3 = TextII.eqClass (TextII.modRel 3) 0 := by
  Hint (strict := true) "同値性から同値類の等号を導く方向を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.classEqIff (TextII.modRelEquiv 3) 3 0).mp`"
  apply (TextII.classEqIff (TextII.modRelEquiv 3) 3 0).mp
  Hint (strict := true) "3-0=3*1 なので証人は1です。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨1, ?_⟩`"
  refine ⟨1, ?_⟩
  Hint (strict := true) "等式を数値計算で確認します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.classEqIff TextII.modRelEquiv

Conclusion "
### 紙の証明
3−0 = 3×1 より、3 と 0 は 3 を法として合同です。同値な二つの代表元は同じ同値類を定めるので、代表元を 3 から 0 に替えても集合は変わりません。
"
