import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 12
Title "二元の鎖の推移性"

Introduction "
第11問では二元の往復を考えました。今度は二回続けて進むとき、中継点を省いても比較できるでしょうか。
"

/-- 二元の鎖の推移性。 -/
Statement : TextII.RelTrans TextII.chainOrder := by
  Hint "三つの元と、前半・後半の比較を受け取りましょう。"
  Hint (hidden := true) "入力例　`intro x y z hxy hyz`"
  intro x y z hxy hyz
  Hint "前半で、同じ元にとどまる場合と先に進む場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {hxy} with he | ⟨hx, hy⟩`"
  rcases hxy with he | ⟨hx, hy⟩
  Hint "等号で出発点を中継点に置き換えます。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "残っているのは後半の比較です。"
  Hint (hidden := true) "入力例　`exact {hyz}`"
  exact hyz
  Hint "前半で先に進んだとき、後半の比較をさらに分けましょう。"
  Hint (hidden := true) "入力例　`rcases {hyz} with he | ⟨hyf, hz⟩`"
  rcases hyz with he | ⟨hyf, hz⟩
  Hint "後半が等号なら、終点を中継点に置き換えます。"
  Hint (hidden := true) "入力例　`subst {z}`"
  subst z
  Hint (strict := true) "前半で得た二つの条件から選言の右側を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inr ⟨{hx}, {hy}⟩`"
  exact Or.inr ⟨hx, hy⟩
  Hint (strict := true) "二回とも先に進むと、中継点について相容れない等号が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : true = false := {hy}.symm.trans {hyf}`"
  have hbad : true = false := hy.symm.trans hyf
  Hint "中継点から導いた等号が不可能なことを示しましょう。"
  Hint (hidden := true) "入力例　`cases {hbad}`"
  cases hbad

NewTheorem TextII.chainOrderAntisymm

Conclusion "
### 証明を振り返る
どちらかが等号なら、他方の比較を使えます。二回とも `false` から `true` へ進むことはできません。これで第10〜12問の三条件がそろいました。
"
