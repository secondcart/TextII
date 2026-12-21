import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 16
Title "商集合を通る写像の一意性"

Introduction "
別の写像 H も `f = H ∘ TextII.projection s` を満たすとします。二つの写像を任意の類 q で比べるには、第12問をどう使えますか。写像の等号を入力 a で読むときは第13回の `congrFun` が使えます。
"

/-- 商集合を通る写像の一意性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  Hint "任意の商型の元 q における値を比較します。"
  Hint (hidden := true) "入力例　`funext q`"
  funext q
  Hint (strict := true) "商写像の全射性を利用して代表元を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective {s} {q} with ⟨a, ha⟩`"
  rcases TextII.projectionSurjective s q with ⟨a, ha⟩
  Hint "{q} を射影された {a} に置き換えます。"
  Hint (hidden := true) "入力例　`rw [← {ha}]`"
  rw [← ha]
  Hint (strict := true) "合成の等号 {hH} を、今選んだ代表元 {a} で評価しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hv : {f} {a} = {H} (TextII.projection {s} {a}) := congrFun {hH} {a}`"
  have hv : f a = H (TextII.projection s a) := congrFun hH a
  Hint "等号の向きを逆にします。"
  Hint (hidden := true) "入力例　`exact {hv}.symm`"
  exact hv.symm

NewTheorem TextII.factorExist

Conclusion "
### 紙の証明
任意の商型の元はある a の同値類です。条件を満たす写像は、この元で必ず f(a) という値を取ります。`congrFun hH a` は写像の等号を a での等号に変えます。したがって二つの候補はどの元でも同じ値を取り、一致します。
"
