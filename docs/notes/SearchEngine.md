# 两层图搜索的控制状态和实际位串

[总定理](../../src/SearchResult.lean) · [工作表与局部测试](Lasso.md) · [空间问题](Two.md)

## 1　逐步执行

取顶点编号宽度 $w$。整张图可能有 $2^w$ 个顶点。枚举四个编号 $s,a,b,c$，依次检验起点、第一类目标、第二类目标、$s$ 到 $a$ 的可达性、$a$ 到 $b$ 的可达性、$b$ 到 $c$ 的一条边以及 $c$ 到 $a$ 的可达性。单列一条边很重要。若三次可达都允许零步而不要求实边，就会把没有后继的同一点错当作循环。

[SearchOuter](../../src/SearchOuter.lean) 将四个编号和九种控制位置压在 $4w+4$ 位内。`Outer.run_check` 消去四重枚举，至多调用 $7\cdot 2^{4w}$ 次子程序。这个数只计算调用次数。`Outer.encode_retry` 给出下一次尝试的逐位减一规则。

[SearchStack](../../src/SearchStack.lean) 将每次可达性调用展开为确定转移。深度 $j+1$ 依次尝试中点 $z$，保存 $j,x,y,z$ 以及正在检查哪一半。左半成立才进入右半。任何一半失败均从下一个中点继续。深度零检验相等或有边。`Stack.run` 同时证明答案和每个中间状态的栈深。即使端点重合、图中没有边、计数器为零，程序也有定义。

[SearchBits](../../src/SearchBits.lean) 与 [SearchStore](../../src/SearchStore.lean) 逐位编码。每个暂停的调用使用 $4w+2$ 位。活动调用有两个标志位、深度、两个端点，枚举时另用 $w+1$ 位表示含 $2^w$ 在内的计数值。[SearchEngine](../../src/SearchEngine.lean) 让外层遇到路径测试便暂停，内层返回后再推进外层。`Engine.faithful` 证明完整控制状态可从编码唯一区分。`Engine.halts` 给出有限执行，沿途每个状态的编码长都不超过 $(w+2)(6(w+1)+8)$，`unique` 排除同一输入的另一个终止答案。

## 2　两层同时占用

[SearchResult](../../src/SearchResult.lean) 的 `Engine.sub_answer` 处理一次退出，`Engine.two` 处理两处历史必然，`Engine.signed` 覆盖严格嵌套的各处同极性的公式。`Engine.workspace` 给出两层均保留时的上界。令 $m$ 是语法树结点数，$w$ 是 `Bridge.W f`，$F=6(w+1)+8$。两条控制串、两套局部测试各 20 帧、行检查 9 帧和两套表合计满足

$$
|\mathrm{dump}(p)|+|\mathrm{dump}(q)|+49F+T_1+T_2\le 2^{4m+16}.
$$

两个控制串有实际逐步执行和位长证明。局部测试仍按 [Gate](../../src/LassoMeter.lean) 的约定执行，主类调用静态类时用经证明等价的返回值。式中 $T_i$ 计表的净数据位。[ExpSpace](ExpSpace.md) 单独实现了表的生成、位寻址和局部指令，证明真实带格数受 $2^{p(n)}$ 约束。此处的抽象数值界仍按原约定使用。[完整语言的单带时间定理](Complete.md) 用另一套判定程序。

## 3　可重跑检查

取两个顶点和起点零。全部 16 张有向图分别试四种目标组合。两目标重合时可使用自环，两点互通时可使用二环。以这一独立条件核对逐步执行的答案和每步控制位长。第二项检查从零位到十二位的 8,191 个字段。

```lean
import SearchResult
open Foundations.Breakpoint
open Foundations.Breakpoint.Engine
def test (D : Search (Fin (2^1))) [DecidableRel D.edge] [DecidablePred D.start]
    [DecidablePred D.first] [DecidablePred D.second] : Nat → State 1 → Bool → Bool
  | 0,_,_ => false
  | k+1,s,b =>
    decide ((dump s).length ≤ 3*frame 1) &&
    match Outer.query s.1 with
    | .stop a => a==b && s.2.isNone
    | _ => test D k (step D s) b
def small (e a b : Nat) : Bool :=
  let edge := fun i j => e.testBit (2*i+j)
  let D : Search (Fin (2^1)) :=
    ⟨fun i => i.val=0,fun i j => edge i.val j.val=true,fun i => i.val=a,fun i => i.val=b⟩
  let truth := (a==0 || edge 0 1) &&
    ((a==b && edge a a) || (edge 0 1 && edge 1 0))
  letI : DecidableRel D.edge := fun i j => inferInstanceAs (Decidable (edge i.val j.val=true))
  letI : DecidablePred D.start := fun i => inferInstanceAs (Decidable (i.val=0))
  letI : DecidablePred D.first := fun i => inferInstanceAs (Decidable (i.val=a))
  letI : DecidablePred D.second := fun i => inferInstanceAs (Decidable (i.val=b))
  test D 900 (Outer.initial 1,none) truth
#eval (List.range 16).all (fun e => (List.range 2).all (fun a => (List.range 2).all (small e a)))
#eval (List.range 13).all (fun w => (List.range (2^w)).all (fun i =>
  let v := Bits.pack w i
  Bits.value v == i && Bits.value (Bits.decrement v) == i-1 && Bits.isZero v == (i==0)))
```
