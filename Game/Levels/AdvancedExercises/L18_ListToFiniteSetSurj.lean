import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 18
Title "有限列から有限集合への写像は全射"

Introduction "教科書の二進符号化・有限0–1列への単射とは別に、講座では有限列からの全射を利用します。"

/-- 有限列から有限集合への写像は全射。 -/
Statement (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  Hint "一般の型の等号判定には古典論理を使います。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "任意の有限集合を取ります。"
  Hint (hidden := true) "入力例：`intro S`。変数名は画面に合わせてください。"
  intro S
  Hint "元を一度ずつ並べたリストを選びます。"
  Hint (hidden := true) "入力例：`refine ⟨S.toList, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨S.toList, ?_⟩
  Hint "リストから有限集合に戻す計算を明示します。"
  Hint (hidden := true) "入力例：`change S.toList.toFinset = S`。変数名は画面に合わせてください。"
  change S.toList.toFinset = S
  Hint "有限集合に戻る既存の定理を利用します。"
  Hint (hidden := true) "入力例：`exact Finset.toList_toFinset S`。変数名は画面に合わせてください。"
  exact Finset.toList_toFinset S

NewDefinition TextII.listToFiniteSet
NewTheorem TextII.quotientRangeEquivValue Finset.toList_toFinset

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 一般の型の等号判定には古典論理を使います。 Lean：`classical`\n2. 仮定を置くか、任意の対象を固定する。 任意の有限集合を取ります。 Lean：`intro S`\n3. 現在のゴールに対応する証明操作を行う。 元を一度ずつ並べたリストを選びます。 Lean：`refine ⟨S.toList, ?_⟩`\n4. 定義上等しい具体的な式に読み替える。 リストから有限集合に戻す計算を明示します。 Lean：`change S.toList.toFinset = S`\n5. 得られた証明を現在の結論に適用する。 有限集合に戻る既存の定理を利用します。 Lean：`exact Finset.toList_toFinset S`"
