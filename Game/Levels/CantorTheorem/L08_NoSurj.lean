import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 8
Title "冪集合への全射は存在しない"

Introduction "
もし D がある f(a) と一致したら、a が D に入ることと入らないことが同値になります。まずこの論理的な矛盾を切り出しましょう。

任意の型と任意の写像について証明します。有限性、無限性、非空性、排中律は仮定していません。
"

/-- 冪集合への全射は存在しない。 -/
Statement {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  Hint "全射であると仮定します。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Branch
    have hpre := hf (TextII.cantorDiagonal f)
    Hint "{hpre} は対角集合に原像があるという主張です。原像を一つ取り出し、その像が対角集合に等しいことを使いましょう。"
    Hint (hidden := true) "入力例　`rcases {hpre} with ⟨d, hd⟩`"
    rcases hpre with ⟨d, hd⟩
  Hint (strict := true) "全射なら対角集合にも原像 d が存在するはずです。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} (TextII.cantorDiagonal {f}) with ⟨d, hd⟩`"
  rcases hf (TextII.cantorDiagonal f) with ⟨d, hd⟩
  Hint "対角集合は {f} {d} と一致しないため矛盾します。"
  Hint (hidden := true) "入力例　`exact TextII.cantorDiagonalNe {f} {d} {hd}.symm`"
  exact TextII.cantorDiagonalNe f d hd.symm

Conclusion "
### 紙の証明
f が全射なら、自分の像に入らない元を集めた対角集合 D にも原像 a がある。f(a) = D を定義に代入すれば、a ∈ D と a ∉ D が同値になる。どちらを仮定しても矛盾する。
"
