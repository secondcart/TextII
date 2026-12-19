import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 25
Title "直積の順序を入れ替える"

Introduction "
A と B の直積に属する任意の組を考えます。集合の順序を入れ替えるなら組の成分をどのように対応させればよいでしょうか。第24問と同じ所属条件を、今度は仮定にも使います。
"

/-- 直積の順序を入れ替える。 -/
Statement (a b : ℕ) (hab : (a, b) ∈ TextII.exerciseA ×ˢ TextII.exerciseB) : (b, a) ∈ TextII.exerciseB ×ˢ TextII.exerciseA := by
  Hint "もとの順序対の所属について、二成分の条件を取り出せる形に直します。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_product] at {hab}`"
  rw [Finset.mem_product] at hab
  Hint "入れ替えた直積の所属も、二成分の条件に書き換えます。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_product]`"
  rw [Finset.mem_product]
  Hint "もとの仮定には必要な二つの所属が逆順で含まれています。"
  Hint (hidden := true) "入力例　`exact ⟨{hab}.2, {hab}.1⟩`"
  exact ⟨hab.2, hab.1⟩

Conclusion "
### 紙の証明
(a,b) が A × B に属するなら、a は A、b は B に属します。したがって、順序を入れ替えた (b,a) は B × A に属します。A × B と B × A が等しいという意味ではありません。

### 紙で考える課題
A = {1, 2, 3}、B = {4, 5} として、A × B と B × A の元をすべて列挙しましょう。二つの直積に共通の元はありますか。理由も説明してください。
"
