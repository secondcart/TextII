import Game.Topics.Inference

World "Inference"
Level 15
Title "具体的な証人を与える存在証明"

Introduction "
構成的な存在証明では条件を満たす具体的な対象を示します。整数の中から x+1=3 を満たす候補を自分で選び、その候補を検証します。
"

/-- 具体的な証人を与える存在証明。表示された命題を証明してください。 -/
Statement : ∃ x : ℤ, x + 1 = 3 := by
  Hint "候補は x=2 です。 で等式の証明を残します。"
  Hint (hidden := true) "候補は x=2 です。`refine ⟨2, ?_⟩` で等式の証明を残します。"
  refine ⟨2, ?_⟩
  Hint "具体的な整数の等式なので  で確認します。"
  Hint (hidden := true) "具体的な整数の等式なので `norm_num` で確認します。"
  norm_num

Conclusion "
証人 2 が明示され、2+1=3 が確認できました。存在が証明されたことと、具体的な証人が提示されたことを意識しましょう。
"
