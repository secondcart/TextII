import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 8
Title "像と逆像の包含"

Introduction "
集合への作用から写像の性質を読み取ります。「すべての集合について」と言われたとき、特に一点集合に適用すると、元についての情報を取り出せます。

単射性も全射性も不要です。逆像と逆写像を混同しないでください。
"

/-- 像と逆像の包含。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  Hint (strict := true) "左辺の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y hy`"
  intro y hy
  Hint (strict := true) "像の所属から原像を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨x, hx, hxy⟩`"
  rcases hy with ⟨x, hx, hxy⟩
  Hint (strict := true) "逆像への所属条件を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {f} {x} ∈ {T} at {hx}`"
  change f x ∈ T at hx
  Hint (strict := true) "原像の値で書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hxy}] at {hx}`"
  rw [hxy] at hx
  Hint (strict := true) "目標は `{y} ∈ {T}` です。得られた所属が目標です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx

NewTheorem TextII.imageInterIffInjective

Conclusion "
### 紙の証明
左辺の元 y には、逆像に属する原像 x があり、f(x) = y である。逆像の定義から f(x) は T に属する。この等式を使って y も T に入ると分かる。
"
