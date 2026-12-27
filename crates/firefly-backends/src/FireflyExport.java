// Writes functions, or the blocks of one function, of the program as JSON. Started by Firefly.
import java.io.PrintWriter;
import java.nio.charset.StandardCharsets;

import ghidra.app.script.GhidraScript;
import ghidra.program.model.address.Address;
import ghidra.program.model.address.AddressSetView;
import ghidra.program.model.block.BasicBlockModel;
import ghidra.program.model.block.CodeBlock;
import ghidra.program.model.block.CodeBlockIterator;
import ghidra.program.model.block.CodeBlockReference;
import ghidra.program.model.block.CodeBlockReferenceIterator;
import ghidra.program.model.listing.Function;
import ghidra.program.model.listing.Instruction;
import ghidra.program.model.listing.Program;
import ghidra.program.model.symbol.FlowType;

public class FireflyExport extends GhidraScript {
    private PrintWriter out;

    private static String text(String s) {
        StringBuilder b = new StringBuilder("\"");
        for (char c : s.toCharArray()) {
            if (c == '"' || c == '\\') {
                b.append('\\').append(c);
            } else if (c < 0x20 || c > 0x7e) {
                b.append(String.format("\\u%04x", (int) c));
            } else {
                b.append(c);
            }
        }
        return b.append('"').toString();
    }

    private static String num(Address a, long shift) {
        return Long.toUnsignedString(a.getOffset() - shift);
    }

    @Override
    public void run() throws Exception {
        String[] args = getScriptArgs();
        // Ghidra moves programs that can be loaded anywhere; the difference is taken off again.
        long shift = 0;
        String original = currentProgram.getOptions(Program.PROGRAM_INFO).getString("ELF Original Image Base", null);
        if (original != null) {
            shift = currentProgram.getImageBase().getOffset() - Long.parseUnsignedLong(original.replaceFirst("^0x", ""), 16);
        }
        try (PrintWriter p = new PrintWriter(args[0], StandardCharsets.UTF_8)) {
            out = p;
            if (args.length == 1) {
                functions(shift);
            } else {
                graph(toAddr(Long.parseUnsignedLong(args[1]) + shift), shift);
            }
            if (p.checkError()) {
                throw new java.io.IOException("the result could not be written");
            }
        }
    }

    private void functions(long shift) throws Exception {
        out.print("{\"functions\":[");
        String comma = "";
        for (Function f : currentProgram.getFunctionManager().getFunctions(true)) {
            monitor.checkCancelled();
            out.print(comma + "{\"addr\":" + num(f.getEntryPoint(), shift) + ",\"name\":" + text(f.getName())
                + ",\"size\":" + f.getBody().getNumAddresses() + "}");
            comma = ",";
        }
        out.print("]}");
    }

    private void graph(Address entry, long shift) throws Exception {
        Function f = getFunctionAt(entry);
        if (f == null) {
            disassemble(entry);
            f = createFunction(entry, null);
        }
        if (f == null) {
            out.print("{\"error\":\"Ghidra makes no function there\"}");
            return;
        }
        out.print("{\"name\":" + text(f.getName()) + ",\"blocks\":[");
        AddressSetView body = f.getBody();
        CodeBlockIterator blocks = new BasicBlockModel(currentProgram).getCodeBlocksContaining(body, monitor);
        String comma = "";
        while (blocks.hasNext()) {
            CodeBlock b = blocks.next();
            out.print(comma + "{\"addr\":" + num(b.getFirstStartAddress(), shift) + ",\"lines\":[");
            comma = "";
            for (Instruction i : currentProgram.getListing().getInstructions(b, true)) {
                StringBuilder hex = new StringBuilder();
                for (byte v : i.getBytes()) {
                    hex.append(String.format("%02x", v));
                }
                out.print(comma + "{\"addr\":" + num(i.getAddress(), shift) + ",\"bytes\":\"" + hex + "\",\"text\":"
                    + text(i.toString()) + "}");
                comma = ",";
            }
            out.print("],\"next\":[");
            comma = "";
            CodeBlockReferenceIterator to = b.getDestinations(monitor);
            while (to.hasNext()) {
                CodeBlockReference r = to.next();
                FlowType how = r.getFlowType();
                if (how.isCall()) {
                    continue;
                }
                out.print(comma + num(r.getDestinationAddress(), shift));
                comma = ",";
            }
            out.print("]}");
            comma = ",";
        }
        out.print("]}");
    }
}
