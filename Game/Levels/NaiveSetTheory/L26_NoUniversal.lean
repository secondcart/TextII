import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 26
Title "補充演習B：限定された集合形成から普遍集合を否定する"

Introduction "
hSep は今回必要な限定されたRussellの条件を満たす対象の存在仮定です。任意の関係 E がこの条件を満たすとは主張していません。
"

/-- 補充演習B：限定された集合形成から普遍集合を否定する。 -/
Statement {U : Type*} (E : U → U → Prop) (hSep : ∀ A : U, ∃ R : U, TextII.BoundedRussellSpec E A R) : ¬ ∃ V : U, ∀ x : U, E x V := by
  Hint (strict := true) "すべての対象を含む V が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "普遍集合の候補 V とその性質を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨V, hV⟩`"
  rcases h with ⟨V, hV⟩
  Hint (strict := true) "限定された集合形成の存在仮定を {V} に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hSep} {V} with ⟨R, hR⟩`"
  rcases hSep V with ⟨R, hR⟩
  Hint (strict := true) "この問題から {R} が {V} の元でないことが分かります。途中で使う `¬{E} {R} {V}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : ¬ {E} {R} {V} := TextII.boundedRussellNotMem {E} {V} {R} {hR}`"
  have hn : ¬ E R V := TextII.boundedRussellNotMem E V R hR
  Hint (strict := true) "普遍集合の仮定からは {R} が {V} の元なので矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn} ({hV} {R})`"
  exact hn (hV R)

Conclusion "
### 紙の証明
すべての対象を含む V があれば、その中で自己所属しないものを集めて R を作れる。V が全対象を含むから R も V に入るはずだが、限定された Russell の議論によって R は V に入らない。よって矛盾する。
"
