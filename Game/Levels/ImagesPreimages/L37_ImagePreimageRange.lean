import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 37
Title "補足：逆像の像は値域との共通部分"

Introduction "
T のうち実際に写像が届く値はどれでしょうか。逆像に戻ってもう一度写すと、原像をもつ元だけが残ります。

逆像を取ってから像を取ると、T のうち実際に値として現れる元だけが残ります。
"

/-- 補足：逆像の像は値域との共通部分。 -/
Statement {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) = T ∩ Set.range f := by
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の出力 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "同値を二方向に分けます。最初は `{y} ∈ {f} '' {f} ⁻¹' {T} → {y} ∈ {T} ∩ range {f}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "逆像の像への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "逆像に属する入力 x と出力の等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, hx, heq⟩`"
  rcases h with ⟨x, hx, heq⟩
  Hint (strict := true) "{T} と値域への所属を別々に示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "逆像への所属を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {f} {x} ∈ {T} at {hx}`"
  change f x ∈ T at hx
  Hint (strict := true) "{y} を {f} {x} に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {heq}]`"
  rw [← heq]
  Hint (strict := true) "目標は `{f} {x} ∈ {T}` です。{f} {x} の所属を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx
  Hint (strict := true) "同じ入力が値域への所属の証人になります。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{x}, {heq}⟩`"
  exact ⟨x, heq⟩
  Hint (strict := true) "逆方向：{T} と値域の共通部分への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "{T} への所属と値域の証人を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hy, ⟨x, heq⟩⟩`"
  rcases h with ⟨hy, ⟨x, heq⟩⟩
  Hint (strict := true) "{x} を像の証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{x}, ?_, {heq}⟩`"
  refine ⟨x, ?_, heq⟩
  Hint (strict := true) "逆像への所属条件を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {f} {x} ∈ {T}`"
  change f x ∈ T
  Hint (strict := true) "{f} {x} を {y} に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{heq}]`"
  rw [heq]
  Hint (strict := true) "{y} の {T} への所属を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hy}`"
  exact hy

Conclusion "
### 証明を振り返る
T の逆像を写し直して得られるのは、T の中で実際に出力として現れる値です。したがって残る部分は T と値域の共通部分です。
"
