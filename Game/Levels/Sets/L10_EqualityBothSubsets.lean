import Game.Topics.Sets

World "Sets"
Level 10
Title "等号と双方向の包含"

Introduction "
集合の等号を二つの包含関係に帰着させる重要命題です。順方向は等しい集合を置き換え、逆方向は外延性を利用します。
"

/-- 等号と双方向の包含。 -/
Statement {α : Type*} (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A := by
  Hint "集合が等しいときの包含と、包含から等号を得る向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "前半は A と B が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "等しい二つの集合を一つの記号にそろえれば、包含の両端が同じになります。"
  Hint (hidden := true) "入力例　`subst {B}`"
  subst B
  Hint "求める二つの包含は、今ではどちらも自分自身への包含です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "包含の出発点から元を一つ選び、その所属を受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "同じ集合への所属を求めているので、いまの仮定だけで足ります。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx
  -- 第5手と共通のヒント（変数名はゴールに合わせて表示）
  intro x hx
  -- 第6手と共通のヒント（変数名はゴールに合わせて表示）
  exact hx
  Hint "逆に、両方向の包含がそろっていると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "元を一方から他方に移す規則を二つに分けましょう。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hAB, hBA⟩`"
  rcases h with ⟨hAB, hBA⟩
  Hint "任意の元を固定し、二集合への所属が同値になることを示します。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "この同値を、所属を移す二方向の含意に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "いま示す含意の出発点に元が属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "包含のうち、出発点から行き先へ進む {hAB} にその所属を渡しましょう。"
  Hint (hidden := true) "入力例　`exact {hAB} {hx}`"
  exact hAB hx
  -- 第13手と共通のヒント（変数名はゴールに合わせて表示）
  intro hx
  -- 第14手と共通のヒント（変数名はゴールに合わせて表示）
  exact hBA hx

Conclusion "
### 紙の証明
A = B なら、どちらに属する元ももう一方に属します。逆に両方向の包含があれば任意の x について x ∈ A と x ∈ B は同値です。集合の外延性により A = B です。
"
