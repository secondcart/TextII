import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 2
Title "3を法とする合同：成立"

Introduction "modRel d m n は m-n=d*k を満たす整数 k が存在することです。第一引数 d を固定すると整数上の二項関係になります。"

/-- 3を法とする合同：成立。表示された命題を証明してください。 -/
Statement : TextII.modRel 3 1 4 := by
  Hint "合同関係を存在命題へ展開します。"
  unfold TextII.modRel
  Hint "1-4=3*(-1) なので -1 を選びます。"
  refine ⟨-1, ?_⟩
  Hint "残る等式を計算します。"
  norm_num

NewDefinition TextII.modRel

Conclusion "証人は負の整数でも構いません。"
