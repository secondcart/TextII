import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 9
Title "全射なら等式が成立"

Introduction "
集合への作用から写像の性質を読み取ります。「すべての集合について」と言われたとき、特に一点集合に適用すると、元についての情報を取り出せます。

全射性は逆方向の包含に必要です。
"

/-- 全射なら等式が成立。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  Hint (strict := true) "相互包含に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint (strict := true) "目標は `{f} '' {f} ⁻¹' {T} ⊆ {T}` です。先ほどの包含を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.reviewImagePreimageSubset {f} {T}`"
  exact TextII.reviewImagePreimageSubset f T
  Hint (strict := true) "逆方向の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y hy`"
  intro y hy
  Hint (strict := true) "全射性で原像を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} {y} with ⟨x, hxy⟩`"
  rcases hf y with ⟨x, hxy⟩
  Hint (strict := true) "像の所属を示す証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{x}, ?_, {hxy}⟩`"
  refine ⟨x, ?_, hxy⟩
  Hint (strict := true) "逆像の所属を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {f} {x} ∈ {T}`"
  change f x ∈ T
  Hint (strict := true) "原像の値を書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hxy}]`"
  rw [hxy]
  Hint (strict := true) "目標は `{y} ∈ {T}` です。元の所属条件です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hy}`"
  exact hy

NewTheorem TextII.reviewImagePreimageSubset

Conclusion "
### 紙の証明
逆像を再び写した集合は常に T に含まれる。逆に T の元 y を一つ取ると、全射性より f(x) = y となる x がある。この x は T の逆像に属するから、y はその像に含まれる。
"
