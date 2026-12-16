import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 13
Title "演習23.1(1)：分出と無制限な内包の違い"

Introduction "演習23.1(1)は説明問題です。分出は既存の集合 A の中から条件を満たす元を取り出します。無制限な内包は A を指定しません。"

/-- 演習23.1(1)：分出と無制限な内包の違い。 -/
Statement {U : Type*} (E : U → U → Prop) (hSep : TextII.SeparationFor E (fun x => ¬ E x x)) (A : U) : ∃ R : U, TextII.ObjectSubset E R A ∧ ¬ E R A := by
  Hint "自己所属しないという条件で A から分出します。"
  Hint (hidden := true) "入力例：`rcases hSep A with ⟨R, hR⟩`。変数名は画面に合わせてください。"
  rcases hSep A with ⟨R, hR⟩
  Hint "得られた R を証人として選びます。"
  Hint (hidden := true) "入力例：`refine ⟨R, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨R, ?_⟩
  Hint "前回証明した限定された Russell の対象の性質を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.boundedRussellBoth E A R hR`。変数名は画面に合わせてください。"
  exact TextII.boundedRussellBoth E A R hR

NewTheorem TextII.separationSubset

Conclusion "R の存在を否定したのではなく、R が A に属さないことを証明しました。これが分出と無制限な内包の違いです。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 自己所属しないという条件で A から分出します。 Lean：`rcases hSep A with ⟨R, hR⟩`\n2. 現在のゴールに対応する証明操作を行う。 得られた R を証人として選びます。 Lean：`refine ⟨R, ?_⟩`\n3. 得られた証明を現在の結論に適用する。 前回証明した限定された Russell の対象の性質を適用します。 Lean：`exact TextII.boundedRussellBoth E A R hR`"
