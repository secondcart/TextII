import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 11
Title "同値性と同値類の等号"

Introduction "
代表元 a, b が同値であることと、二つの同値類が集合として等しいことを結びます。順方向では共通の元を一つ、逆方向では移し替える所属を一つ探します。
"

/-- 同値性と同値類の等号。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : R a b ↔ TextII.eqClass R a = TextII.eqClass R b := by
  Hint (strict := true) "同値を二方向に分けます。最初は `{R} {a} {b} → TextII.eqClass {R} {a} = TextII.eqClass {R} {b}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{a} と {b} が同値と仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hab`"
  intro hab
  Hint (strict := true) "前問の定理に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.classEqOfCommon {h} {a} {b}`"
  apply TextII.classEqOfCommon h a b
  Hint (strict := true) "共通の元として {a} を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{a}, ?_, ?_⟩`"
  refine ⟨a, ?_, ?_⟩
  Hint (strict := true) "{a} は自身の同値類に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.refl {a}`"
  exact h.refl a
  Hint (strict := true) "{a} は {b} の同値類にも属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hab}`"
  exact hab
  Hint (strict := true) "逆方向では同値類の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro heq`"
  intro heq
  Hint (strict := true) "{a} 自身の同値類への所属を得ます。途中で使う `{a} ∈ TextII.eqClass {R} {a}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have ha : {a} ∈ TextII.eqClass {R} {a} := {h}.refl {a}`"
  have ha : a ∈ TextII.eqClass R a := h.refl a
  Hint (strict := true) "{ha} の集合を等号で書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{heq}] at {ha}`"
  rw [heq] at ha
  Hint (strict := true) "残る所属が {R} {a} {b} の証明です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha}`"
  exact ha

NewTheorem TextII.classEqOfCommon

Conclusion "
### 紙の証明
R a b なら反射性により a は両方の類に属し、共通の元をもつ二つの類は一致します。逆に二つの類が等しければ、自分の類に属する a は b の類にも属します。これは R a b です。
"
