import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 13
Title "分出と無制限な内包の違い"

Introduction "
この問題は説明問題です。分出は既存の集合 A の中から条件を満たす元を取り出します。無制限な内包は A を指定しません。
"

/-- 分出と無制限な内包の違い。 -/
Statement {U : Type*} (E : U → U → Prop) (hSep : TextII.SeparationFor E (fun x => ¬ E x x)) (A : U) : ∃ R : U, TextII.ObjectSubset E R A ∧ ¬ E R A := by
  Hint (strict := true) "自己所属しないという条件で {A} から分出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hSep} {A} with ⟨R, hR⟩`"
  rcases hSep A with ⟨R, hR⟩
  Hint (strict := true) "得られた {R} を証人として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{R}, ?_⟩`"
  refine ⟨R, ?_⟩
  Hint (strict := true) "前回証明した限定された Russell の対象の性質を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.boundedRussellBoth {E} {A} {R} {hR}`"
  exact TextII.boundedRussellBoth E A R hR

NewTheorem TextII.separationSubset

Conclusion "
### 紙の証明
分出によって A の元のうち自分自身に属さないものを集めて R とする。出発点を A に限ったので R は A の部分集合である。もし R 自身も A の元なら自己所属がその否定と同値になり、矛盾する。
"
