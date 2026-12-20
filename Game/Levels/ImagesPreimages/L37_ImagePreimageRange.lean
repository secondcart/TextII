import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 37
Title "逆像の像は値域との共通部分"

Introduction "
全射性を仮定しないとき、T のどの部分が戻ってくるでしょうか。第13回の `Set.range f` を使い、元の集合に入る条件と、実際に出力できる条件に分けて考えます。
"

/-- 逆像の像は値域との共通部分。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) = T ∩ Set.range f := by
  Hint "集合の外延性で、任意の出力 y について左右の所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext y`"
  ext y
  Hint "同値を二方向に分けます。最初は `{y} ∈ {f} '' {f} ⁻¹' {T} → {y} ∈ {T} ∩ range {f}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "逆像の像への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "逆像に属する入力 x と出力の等号を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨x, hx, heq⟩`"
  rcases h with ⟨x, hx, heq⟩
  Hint "{T} と値域への所属を別々に示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "逆像への所属を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) "入力例　`change {f} {x} ∈ {T} at {hx}`"
  change f x ∈ T at hx
  Hint "{y} を {f} {x} に置き換えます。"
  Hint (hidden := true) "入力例　`rw [← {heq}]`"
  rw [← heq]
  Hint "目標は `{f} {x} ∈ {T}` です。{f} {x} の所属を使います。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx
  Hint "同じ入力が値域への所属の証人になります。"
  Hint (hidden := true) "入力例　`exact ⟨{x}, {heq}⟩`"
  exact ⟨x, heq⟩
  Hint "逆方向：{T} と値域の共通部分への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "{T} への所属と値域の証人を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hy, ⟨x, heq⟩⟩`"
  rcases h with ⟨hy, ⟨x, heq⟩⟩
  Hint "{x} を像の証人に選びます。"
  Hint (hidden := true) "入力例　`refine ⟨{x}, ?_, {heq}⟩`"
  refine ⟨x, ?_, heq⟩
  Hint "逆像への所属条件を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) "入力例　`change {f} {x} ∈ {T}`"
  change f x ∈ T
  Hint "{f} {x} を {y} に書き換えます。"
  Hint (hidden := true) "入力例　`rw [{heq}]`"
  rw [heq]
  Hint "{y} の {T} への所属を使います。"
  Hint (hidden := true) "入力例　`exact {hy}`"
  exact hy

Conclusion "
### 証明を振り返る
T の逆像を写し直して得られるのは、T の中で実際に出力として現れる値です。したがって残る部分は T と値域の共通部分です。

### 紙で考える課題

整数を 2 倍する写像 `f : ℤ → ℤ` と `T = {1, 2, 3, 4}` について、T の逆像、その像、T と値域の共通部分をそれぞれ求めましょう。元に戻らない点にはどんな特徴がありますか。
"
