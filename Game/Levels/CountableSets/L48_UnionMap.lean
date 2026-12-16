import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 48
Title "依存する直積から和集合への全射"

Introduction "依存する直積から和集合への全射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 依存する直積から和集合への全射。 -/
Statement {α : Type*} (A : ℕ → Set α) : Function.Surjective (TextII.unionMap A) := by
  Hint "和集合の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "xが所属する集合の添字を取り出します。"
  Hint (hidden := true) "入力例：`rcases Set.mem_iUnion.mp x.property with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases Set.mem_iUnion.mp x.property with ⟨n, hn⟩
  Hint "添字とその集合の元を証人として選びます。"
  Hint (hidden := true) "入力例：`refine ⟨⟨n, ⟨x.val, hn⟩⟩, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨⟨n, ⟨x.val, hn⟩⟩, ?_⟩
  Hint "和集合の部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "値は同じxです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.unionMap
NewTheorem TextII.countableUnion

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 和集合の任意の元を取ります。 Lean：`intro x`\n2. 仮定を分解し、必要な証人や条件を取り出す。 xが所属する集合の添字を取り出します。 Lean：`rcases Set.mem_iUnion.mp x.property with ⟨n, hn⟩`\n3. 現在のゴールに対応する証明操作を行う。 添字とその集合の元を証人として選びます。 Lean：`refine ⟨⟨n, ⟨x.val, hn⟩⟩, ?_⟩`\n4. 結論を導く定理の前提を新たな目標とする。 和集合の部分型の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n5. 両辺が定義上等しいことを確認する。 値は同じxです。 Lean：`rfl`"
