"""Independent modular VOp evaluator for generated machine-code tests."""


def evaluate(ops, inputs, modulus):
    tape = []
    ok = True
    for op, a, *args in ops:
        match op:
            case "loadInput":
                value = inputs[a]
            case "loadConst":
                value = a
            case "addWires":
                value = tape[a] + tape[args[0]]
            case "subWires":
                value = tape[a] - tape[args[0]]
            case "mulWires":
                value = tape[a] * tape[args[0]]
            case "scaleWire":
                value = a * tape[args[0]]
            case "negWire":
                value = -tape[a]
            case "assertZero":
                ok = ok and tape[a] == 0
                continue
            case _:
                raise ValueError(op)
        tape.append(value % modulus)
    return tape, ok
