import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 21
Title "同値関係を一往復して復元する"

Introduction "
関係 R から同値類全体を作り、そこから関係を作り直します。同じ類に入ることと `R a b` が同値だと示せば、情報を失っていないと言えます。
"

/-- 同値関係を一往復して復元する。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) : TextII.sameBlock (TextII.classes R) a b ↔ R a b := by
  Hint "双方向を示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{a},{b} が同じ同値類に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hab`"
  intro hab
  Hint "共通のブロックを取り出します。"
  Hint (hidden := true) "入力例　`rcases {hab} with ⟨S, hS, ha, hb⟩`"
  rcases hab with ⟨S, hS, ha, hb⟩
  Hint "{S} が c の同値類であることを取り出します。"
  Hint (hidden := true) "入力例　`rcases {hS} with ⟨c, heq⟩`"
  rcases hS with ⟨c, heq⟩
  Hint "{S} を {c} の同値類に置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "{a} の所属を関係に変えます。"
  Hint (hidden := true) "入力例　`simp only [TextII.mem_eqClass] at {ha}`"
  simp only [TextII.mem_eqClass] at ha
  Hint "{b} の所属を関係に変えます。"
  Hint (hidden := true) "入力例　`simp only [TextII.mem_eqClass] at {hb}`"
  simp only [TextII.mem_eqClass] at hb
  Hint "{a} から {c}、{c} から {b} をつなぎます。"
  Hint (hidden := true) "入力例　`exact {h}.trans {ha} ({h}.symm {hb})`"
  exact h.trans ha (h.symm hb)
  Hint "逆向きでは {R} {a} {b} を仮定します。"
  Hint (hidden := true) "入力例　`intro hab`"
  intro hab
  Hint "仮定と反射性だけで両方の所属を示せるのは、どの元を代表元とする類でしょうか。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.eqClass {R} {b}, ⟨{b}, rfl⟩, {hab}, {h}.refl {b}⟩`"
  exact ⟨TextII.eqClass R b, ⟨b, rfl⟩, hab, h.refl b⟩

NewTheorem TextII.partitionEquiv

Conclusion "
### 紙の証明
共通の類の代表元を c とすれば `R a c` と `R b c` です。後者を反転してつなぐと `R a b` です。逆に `R a b` なら a と b はともに b の類に入ります。よって元の関係を復元できます。
"
