import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 8
Title "逆像を写し直すと元の集合に含まれる"

Introduction "
終域の部分集合 `T` の逆像を取り、もう一度 `f` で写します。もともと `T` にない値が紛れ込むことはあるでしょうか。第15回の包含を、今回は所属の定義から示しましょう。
"

/-- 逆像を写し直すと元の集合に含まれる。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  Hint "逆像をもう一度写して得られる出力を取ります。"
  Hint (hidden := true) "入力例　`intro y hy`"
  intro y hy
  Hint "その出力を生む入力と、逆像への所属を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hy} with ⟨x, hx, hxy⟩`"
  rcases hy with ⟨x, hx, hxy⟩
  Hint "逆像に入るとは、その入力の像がどこに入ることですか。"
  Hint (hidden := true) "入力例　`change {f} {x} ∈ {T} at {hx}`"
  change f x ∈ T at hx
  Hint "入力の像を、最初に取った出力で置き換えます。"
  Hint (hidden := true) "入力例　`rw [{hxy}] at {hx}`"
  rw [hxy] at hx
  Hint "今書き換えた所属が、求める結論です。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx

NewTheorem TextII.imageInterIffInjective
DisabledTheorem TextII.imagePreimageSubset

Conclusion "
### 紙の証明
`y` が逆像の像に入るなら、`x ∈ f ⁻¹' T` かつ `f x = y` となる入力があります。逆像の定義より `f x ∈ T` ですから、`y ∈ T` です。写像に仮定は要りません。
"
